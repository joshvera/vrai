// `Spock: Check model`: runs the checker on the saved file and shows each failure at its
// declaration. Experimental (spock.experimental.check). The language server is not involved.
import { readFile } from 'node:fs/promises';
import * as vscode from 'vscode';
import { CHECK_MODEL_SETTING, CHECK_SETTING, matchesDocument, runCheck, type Finding, type ModelResult, type Range, type TraceStep } from './check';
import { declarationAt, describeAction, renderStep, selectWalk, Session, type Shown, Walk } from './counterexample';
import { resolveServer, SERVER_PATH_SETTING } from './server';

export const CHECK_COMMAND = 'spock.checkModel';
export const SHOW_COMMAND = 'spock.showCounterexample';
export const NEXT_COMMAND = 'spock.counterexampleNext';
export const PREVIOUS_COMMAND = 'spock.counterexamplePrevious';
const SOURCE = 'spock check';

interface Tracked {
  document: vscode.TextDocument;
  collection: vscode.DiagnosticCollection;
  sources: ReadonlyMap<string, Buffer>;
  pending: { controller: AbortController; changes: Set<string> } | undefined;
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
        case 'clean':
          return `${result.model}: no violation reported (engine check)`;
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
  const tracked = new Map<string, Tracked>();
  const session = new Session();

  /** Reveals a step if the document, the run and the walk are still the ones the user chose from. */
  const present = async (document: vscode.TextDocument, lease: Shown, walk: Walk, move: (walk: Walk) => TraceStep | undefined): Promise<void> => {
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
    if (link !== undefined) {
      const target = await vscode.workspace.openTextDocument(vscode.Uri.file(link.file));
      if (!session.valid(document.uri.toString(), lease, document.version) || target.isDirty) return;
      const editor = await vscode.window.showTextDocument(target, { preview: false });
      if (!session.valid(document.uri.toString(), lease, document.version) || target.isDirty) return;
      const range = toRange(link.range);
      editor.selection = new vscode.Selection(range.start, range.end);
      editor.revealRange(range, vscode.TextEditorRevealType.InCenterIfOutsideViewport);
    }
  };

  const walkFor = async (document: vscode.TextDocument): Promise<{ lease: Shown; walk: Walk } | undefined> => {
    const key = document.uri.toString();
    const chosen = await selectWalk(session, key, () => document.version, async walks => {
      const pick = await vscode.window.showQuickPick(walks.map(w => ({ label: w.model, walk: w })), { placeHolder: 'Model' });
      return pick?.walk;
    });
    if (chosen === undefined && session.current(key, document.version) === undefined) {
      void vscode.window.showInformationMessage('Spock: there is no current counterexample. Run Check model first.');
    }
    return chosen;
  };

  const withWalk = (move: (walk: Walk) => TraceStep | undefined) => async (): Promise<void> => {
    const document = vscode.window.activeTextEditor?.document;
    if (document === undefined) return;
    const chosen = await walkFor(document);
    if (chosen !== undefined) await present(document, chosen.lease, chosen.walk, move);
  };

  // Own a collection per checked entry. Shared imports can carry results from
  // several entries, independently of one another and of the language server.
  const invalidate = (entry: Tracked): void => {
    entry.pending?.controller.abort();
    entry.pending = undefined;
    entry.collection.clear();
    session.invalidate(entry.document.uri.toString());
  };

  const affected = (uri: vscode.Uri): Tracked[] =>
    [...tracked.values()].filter(t => t.document.uri.toString() === uri.toString() || t.sources.has(uri.fsPath));

  const run = async (document: vscode.TextDocument): Promise<void> => {
    const key = document.uri.toString();
    if (document.uri.scheme !== 'file' || document.isDirty || document.isClosed) return;
    let entry = tracked.get(key);
    if (!entry) {
      entry = { document, collection: vscode.languages.createDiagnosticCollection(), sources: new Map(), pending: undefined };
      tracked.set(key, entry);
    }
    invalidate(entry);
    const controller = new AbortController();
    const changes = new Set<string>();
    entry.pending = { controller, changes };
    const version = document.version;
    const configuration = vscode.workspace.getConfiguration();
    const folder = vscode.workspace.getWorkspaceFolder(document.uri)?.uri.fsPath ?? process.cwd();
    const server = await resolveServer(configuration.get<unknown>(SERVER_PATH_SETTING), process.env, folder);
    if (controller.signal.aborted) return;
    if (server.kind !== 'ready') {
      entry.pending = undefined;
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
    if (controller.signal.aborted || tracked.get(key)?.pending?.controller !== controller) return;
    if (result.kind === 'done') {
      entry.sources = result.sources;
      // Imports may have changed after graph verification, even during cleanup.
      // Remove before reading so another event at the await queues a fresh check.
      for (const file of changes) {
        changes.delete(file);
        const checked = result.sources.get(file);
        if (!checked) continue;
        const bytes = await readFile(file).catch(() => undefined);
        if (controller.signal.aborted) return;
        if (!bytes?.equals(checked)) {
          invalidate(entry);
          vscode.window.setStatusBarMessage('Spock: stale check result discarded', 5000);
          return;
        }
      }
    }
    entry.pending = undefined;
    switch (result.kind) {
      case 'stale':
        channel.appendLine(`check: stale result discarded: ${result.reason}`);
        vscode.window.setStatusBarMessage('Spock: stale check result discarded', 5000);
        return;
      case 'failed':
        channel.appendLine(`check failed: ${result.message}`);
        void vscode.window.showErrorMessage(`Spock check failed: ${result.message}`);
        return;
      case 'done': {
        // The CLI reads disk. Never project a verified disk location onto a
        // different in-memory version of the entry or any of its imports.
        if (vscode.workspace.textDocuments.some(doc => {
          if (doc.uri.scheme !== 'file') return false;
          const bytes = entry.sources.get(doc.uri.fsPath);
          return bytes && (doc.isDirty || !matchesDocument(bytes, doc.getText()));
        })) {
          vscode.window.setStatusBarMessage('Spock: save changed sources before checking', 5000);
          return;
        }
        const byFile = new Map<string, vscode.Diagnostic[]>();
        for (const model of result.models) {
          if (model.kind !== 'violation') continue;
          for (const found of model.findings) {
            const file = found.location.kind === 'declaration' ? found.location.file : document.uri.fsPath;
            const list = byFile.get(file) ?? [];
            list.push(diagnosticFor(document, model, found));
            byFile.set(file, list);
          }
        }
        entry.collection.set([...byFile].map(([file, list]) => [vscode.Uri.file(file), list]));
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

  const watcher = vscode.workspace.createFileSystemWatcher('**/*.spock');
  const changedOnDisk = async (uri: vscode.Uri): Promise<void> => {
    // Record the event for every running check before awaiting any reads.
    // Its new imports may not be in the previously published graph.
    const snapshots = new Map<Tracked, Buffer>();
    for (const entry of tracked.values()) {
      if (entry.pending) {
        entry.pending.changes.add(uri.fsPath);
      } else {
        const checked = entry.sources.get(uri.fsPath);
        if (checked) snapshots.set(entry, checked);
      }
    }
    if (!snapshots.size) return;
    // A late save notification must not invalidate a newer check of the same bytes.
    const bytes = await readFile(uri.fsPath).catch(() => undefined);
    for (const [entry, checked] of snapshots) {
      if (!entry.pending && entry.sources.get(uri.fsPath) === checked && !bytes?.equals(checked)) invalidate(entry);
    }
  };

  context.subscriptions.push(
    watcher.onDidChange(changedOnDisk),
    watcher.onDidDelete(changedOnDisk),
    watcher.onDidCreate(changedOnDisk),
    new vscode.Disposable(() => {
      for (const entry of tracked.values()) {
        invalidate(entry);
        entry.collection.dispose();
      }
      tracked.clear();
    }),
    watcher,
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
      if (pick !== undefined) await present(document, lease, walk, w => w.jump(pick.index));
    }),
    // An edit makes any shown or running result stale. Saving a checked file reruns it.
    vscode.workspace.onDidChangeTextDocument(event => {
      if (event.contentChanges.length) affected(event.document.uri).forEach(invalidate);
    }),
    vscode.workspace.onDidSaveTextDocument(document => {
      if (enabled() && document.uri.scheme === 'file') {
        for (const entry of affected(document.uri)) void run(entry.document);
      }
    }),
    vscode.workspace.onDidCloseTextDocument(document => {
      const key = document.uri.toString();
      const entry = tracked.get(key);
      if (!entry) return;
      invalidate(entry);
      entry.collection.dispose();
      tracked.delete(key);
    }),
  );
}
