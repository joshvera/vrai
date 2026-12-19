// `Spock: Check model`: runs the checker on the saved file and shows each failure at its
// declaration. Experimental (spock.experimental.check). The language server is not involved.
import * as vscode from 'vscode';
import { CHECK_MODEL_SETTING, CHECK_SETTING, runCheck, type Finding, type ModelResult, type Range, type TraceStep } from './check';
import { declarationAt, describeAction, renderStep, Session, type Shown, Walk } from './counterexample';
import { resolveServer, SERVER_PATH_SETTING } from './server';

export const CHECK_COMMAND = 'spock.checkModel';
export const SHOW_COMMAND = 'spock.showCounterexample';
export const NEXT_COMMAND = 'spock.counterexampleNext';
export const PREVIOUS_COMMAND = 'spock.counterexamplePrevious';
const SOURCE = 'spock check';

interface Tracked {
  /** Aborts the run in flight for this document, if any. */
  controller: AbortController | undefined;
}

function enabled(): boolean {
  return vscode.workspace.getConfiguration().get<boolean>(CHECK_SETTING) === true;
}

function toRange(range: Range): vscode.Range {
  return new vscode.Range(range.start.line, range.start.character, range.end.line, range.end.character);
}

function diagnosticFor(document: vscode.TextDocument, result: Extract<ModelResult, { kind: 'violation' }>, found: Finding) {
  const expected = result.expected ? ' (expected by the model\'s `expect`)' : '';
  const severity = result.expected ? vscode.DiagnosticSeverity.Information : vscode.DiagnosticSeverity.Error;
  if (found.location.kind === 'declaration') {
    const diagnostic = new vscode.Diagnostic(toRange(found.location.range), `${found.message}${expected}`, severity);
    diagnostic.source = SOURCE;
    diagnostic.code = found.code;
    return diagnostic;
  }
  const where = found.location.module === null ? 'a module the checker did not name' : found.location.module;
  const first = document.lineAt(0).range;
  const diagnostic = new vscode.Diagnostic(
    first,
    `${found.message}${expected}. The invariant is declared in ${where}; no verified source location is available, so this is shown on the file.`,
    severity,
  );
  diagnostic.source = SOURCE;
  diagnostic.code = found.code;
  return diagnostic;
}

function summary(models: ModelResult[]): string {
  return models
    .map(result => {
      switch (result.kind) {
        case 'unbound':
          return `${result.model}: no violation reported, but the report carries no source identity (#559), so this is not shown as safe`;
        case 'violation':
          return `${result.model}: ${result.invariant} violated${result.expected ? ' (expected)' : ''}`;
        case 'error':
          return `${result.model ?? 'check'}: ${result.message}`;
        case 'other':
          return `${result.model}: ${result.outcome}, not a pass`;
      }
    })
    .join('; ');
}

export function registerCheck(context: vscode.ExtensionContext, channel: vscode.OutputChannel): void {
  const collection = vscode.languages.createDiagnosticCollection('spock-check');
  const tracked = new Map<string, Tracked>();
  const session = new Session();

  /** Reveals a step if the document, the run and the walk are still the ones the user chose from. */
  const present = (document: vscode.TextDocument, lease: Shown, walk: Walk, move: (walk: Walk) => TraceStep | undefined): void => {
    if (!session.valid(document.uri.toString(), lease, document.version)) {
      vscode.window.setStatusBarMessage('Spock: the counterexample is out of date, run Check model again', 5000);
      return;
    }
    const step = move(walk);
    if (step === undefined) {
      void vscode.window.showInformationMessage(`Spock: ${walk.model} has no recorded states.`);
      return;
    }
    channel.appendLine(`${walk.model}: ${renderStep(step, walk.steps.length)}`);
    channel.show(true);
    vscode.window.setStatusBarMessage(`Spock ${walk.model}: state ${step.index}/${walk.steps.length - 1} ${describeAction(step)}`, 8000);
    const link = declarationAt(step);
    const editor = vscode.window.visibleTextEditors.find(e => e.document === document);
    if (link !== undefined && editor !== undefined) {
      const range = toRange(link.range);
      editor.selection = new vscode.Selection(range.start, range.end);
      editor.revealRange(range, vscode.TextEditorRevealType.InCenterIfOutsideViewport);
    }
  };

  const walkFor = async (document: vscode.TextDocument): Promise<{ lease: Shown; walk: Walk } | undefined> => {
    const lease = session.current(document.uri.toString(), document.version);
    if (lease === undefined || lease.walks.length === 0) {
      void vscode.window.showInformationMessage('Spock: there is no current counterexample. Run Check model first.');
      return undefined;
    }
    if (lease.walks.length === 1) return { lease, walk: lease.walks[0] };
    const pick = await vscode.window.showQuickPick(lease.walks.map(w => ({ label: w.model, walk: w })), { placeHolder: 'Model' });
    return pick === undefined ? undefined : { lease, walk: pick.walk };
  };

  const withWalk = (move: (walk: Walk) => TraceStep | undefined) => async (): Promise<void> => {
    const document = vscode.window.activeTextEditor?.document;
    if (document === undefined) return;
    const chosen = await walkFor(document);
    if (chosen !== undefined) present(document, chosen.lease, chosen.walk, move);
  };

  const invalidate = (document: vscode.TextDocument): void => {
    const entry = tracked.get(document.uri.toString());
    entry?.controller?.abort();
    if (entry) entry.controller = undefined;
    collection.delete(document.uri);
    session.invalidate(document.uri.toString());
  };

  const run = async (document: vscode.TextDocument): Promise<void> => {
    const key = document.uri.toString();
    if (document.uri.scheme !== 'file') return;
    // Nothing from the previous run stays navigable once a replacement starts.
    session.begin(key);
    tracked.get(key)?.controller?.abort();
    const controller = new AbortController();
    tracked.set(key, { controller });
    const version = document.version;
    const configuration = vscode.workspace.getConfiguration();
    const folder = vscode.workspace.getWorkspaceFolder(document.uri)?.uri.fsPath ?? process.cwd();
    const server = await resolveServer(configuration.get<unknown>(SERVER_PATH_SETTING), process.env, folder);
    if (server.kind !== 'ready') {
      void vscode.window.showErrorMessage(server.message);
      return;
    }
    const model = configuration.get<string>(CHECK_MODEL_SETTING);
    const result = await runCheck({
      spock: server.launch.command,
      file: document.uri.fsPath,
      documentText: document.getText(),
      model,
      signal: controller.signal,
      isCurrent: () => !document.isDirty && document.version === version,
    });
    if (controller.signal.aborted || tracked.get(key)?.controller !== controller) return;
    switch (result.kind) {
      case 'stale':
        collection.delete(document.uri);
        channel.appendLine(`check: stale result discarded: ${result.reason}`);
        vscode.window.setStatusBarMessage('Spock: stale check result discarded', 5000);
        return;
      case 'failed':
        collection.delete(document.uri);
        channel.appendLine(`check failed: ${result.message}`);
        void vscode.window.showErrorMessage(`Spock check failed: ${result.message}`);
        return;
      case 'done': {
        const diagnostics = result.models.flatMap(model =>
          model.kind === 'violation' ? model.findings.map(found => diagnosticFor(document, model, found)) : [],
        );
        collection.set(document.uri, diagnostics);
        session.publish(
          key,
          version,
          result.models.flatMap(m => (m.kind === 'violation' && m.trace.length > 0 ? [new Walk(m.model, m.trace)] : [])),
        );
        const text = `Spock: ${summary(result.models)}`;
        channel.appendLine(text);
        vscode.window.setStatusBarMessage(text, 8000);
      }
    }
  };

  context.subscriptions.push(
    collection,
    vscode.commands.registerCommand(CHECK_COMMAND, async () => {
      const document = vscode.window.activeTextEditor?.document;
      if (!enabled()) {
        void vscode.window.showInformationMessage(`Spock: set ${CHECK_SETTING} to run the experimental model check.`);
        return;
      }
      if (document?.languageId !== 'spock') {
        void vscode.window.showInformationMessage('Spock: open a .spock file to check.');
        return;
      }
      if (document.uri.scheme !== 'file') {
        void vscode.window.showInformationMessage('Spock: only files on disk can be checked, not other documents such as a git revision.');
        return;
      }
      if (document.isDirty || document.isUntitled) {
        void vscode.window.showInformationMessage('Spock: save the file first. The checker reads it from disk.');
        return;
      }
      await run(document);
    }),
    vscode.commands.registerCommand(NEXT_COMMAND, withWalk(walk => walk.next())),
    vscode.commands.registerCommand(PREVIOUS_COMMAND, withWalk(walk => walk.previous())),
    vscode.commands.registerCommand(SHOW_COMMAND, async () => {
      const document = vscode.window.activeTextEditor?.document;
      if (document === undefined) return;
      const chosen = await walkFor(document);
      if (chosen === undefined) return;
      const { lease, walk } = chosen;
      const items = walk.steps.map(step => ({
        label: `${step.index}: ${describeAction(step)}`,
        description: step.changed.join(', '),
        detail: step.fields.map(f => `${f.name} = ${f.value}`).join('  '),
        index: step.index,
      }));
      const pick = await vscode.window.showQuickPick(items, { placeHolder: `Counterexample states of ${walk.model}` });
      // The picker was open across an await: present() revalidates document, run and walk.
      if (pick !== undefined) present(document, lease, walk, w => w.jump(pick.index));
    }),
    // An edit makes any shown or running result stale. Saving a checked file reruns it.
    vscode.workspace.onDidChangeTextDocument(event => {
      if (event.contentChanges.length > 0 && tracked.has(event.document.uri.toString())) invalidate(event.document);
    }),
    vscode.workspace.onDidSaveTextDocument(document => {
      if (enabled() && document.uri.scheme === 'file' && tracked.has(document.uri.toString())) void run(document);
    }),
    vscode.workspace.onDidCloseTextDocument(document => {
      invalidate(document);
      tracked.delete(document.uri.toString());
    }),
  );
}
