// `Spock: Check model`: runs the checker on the saved file and shows each failure at its
// declaration. Experimental (spock.experimental.check). The language server is not involved.
import * as vscode from 'vscode';
import { CHECK_MODEL_SETTING, CHECK_SETTING, runCheck, type Finding, type ModelResult, type Range } from './check';
import { resolveServer, SERVER_PATH_SETTING } from './server';

export const CHECK_COMMAND = 'spock.checkModel';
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
  const where = found.location.module === null ? 'another file' : found.location.module;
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
        case 'safe':
          return `${result.model}: no violation found (engine only, not certified)`;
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

  const invalidate = (document: vscode.TextDocument): void => {
    const entry = tracked.get(document.uri.toString());
    entry?.controller?.abort();
    if (entry) entry.controller = undefined;
    collection.delete(document.uri);
  };

  const run = async (document: vscode.TextDocument): Promise<void> => {
    const key = document.uri.toString();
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
      if (document.isDirty || document.isUntitled) {
        void vscode.window.showInformationMessage('Spock: save the file first. The checker reads it from disk.');
        return;
      }
      await run(document);
    }),
    // An edit makes any shown or running result stale. Saving a checked file reruns it.
    vscode.workspace.onDidChangeTextDocument(event => {
      if (event.contentChanges.length > 0 && tracked.has(event.document.uri.toString())) invalidate(event.document);
    }),
    vscode.workspace.onDidSaveTextDocument(document => {
      if (enabled() && tracked.has(document.uri.toString())) void run(document);
    }),
    vscode.workspace.onDidCloseTextDocument(document => {
      invalidate(document);
      tracked.delete(document.uri.toString());
    }),
  );
}
