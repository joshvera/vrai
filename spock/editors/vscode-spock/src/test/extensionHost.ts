// Run in an isolated VS Code Extension Host with the real language server and checker.
import { strict as assert } from 'node:assert';
import { promises, writeFileSync } from 'node:fs';
import { basename, join } from 'node:path';
import * as vscode from 'vscode';

function waitFor(message: string, condition: () => boolean): Promise<void> {
  return new Promise((resolve, reject) => {
    const listener = vscode.languages.onDidChangeDiagnostics(check);
    const timer = setTimeout(() => {
      listener.dispose();
      reject(new Error(message));
    }, 15000);
    function check(): void {
      if (condition()) {
        clearTimeout(timer);
        listener.dispose();
        resolve();
      }
    }
    check();
  });
}

export async function run(): Promise<void> {
  const root = process.env.SPOCK_TEST_WORKSPACE;
  assert(root, 'need a private test directory');
  const standalone = process.env.SPOCK_TEST_MODE === 'standalone';
  if (standalone) assert(!vscode.workspace.workspaceFolders?.length, 'must run without a workspace folder');
  else assert.equal(vscode.workspace.workspaceFolders?.[0]?.uri.fsPath, root);
  const lib = vscode.Uri.file(join(root, 'lib.spock'));
  const main = vscode.Uri.file(join(root, 'main.spock'));
  const broken = vscode.Uri.file(join(root, 'broken.spock'));
  const source = `struct State { x: Int }
impl State {
  action init() -> State { State { x: 0 } }
  action stay(self) -> State { self }
  /* 🐣 */ fn ok(self) -> Bool { self.x > 0 }
}
`;
  writeFileSync(lib.fsPath, source);
  writeFileSync(main.fsPath, `use lib;
${source}
model m { init = lib::State::init; next = lib::State::stay; invariants = [lib::State::ok]; deadlock = false; }
`);
  writeFileSync(broken.fsPath, 'this is not spock\n');
  const entry = await vscode.workspace.openTextDocument(main);
  const error = await vscode.workspace.openTextDocument(broken);
  await vscode.window.showTextDocument(entry, { preview: false });
  const diagnostics = (uri: vscode.Uri) => vscode.languages.getDiagnostics(uri);
  const checks = (uri: vscode.Uri) => diagnostics(uri).filter(d => d.source === 'spock check');
  const hasLsp = () => diagnostics(error.uri).some(d => d.source === 'spock');
  await waitFor('missing language server diagnostic', hasLsp);
  const other = vscode.languages.createDiagnosticCollection('independent-source');
  other.set(lib, [new vscode.Diagnostic(new vscode.Range(0, 0, 0, 1), 'independent')]);
  try {
    await vscode.commands.executeCommand('spock.checkModel');
    assert.equal(checks(main).length, 0, 'a local namesake must never receive an imported finding');
    assert.equal(checks(lib).length, 1);
    const diagnostic = checks(lib)[0];
    assert(!vscode.workspace.textDocuments.some(doc => doc.uri.fsPath === lib.fsPath));
    await repairDuringCleanup(lib, source.replace('> 0', '>= 0'), standalone);
    await vscode.commands.executeCommand('spock.counterexampleNext');
    assert.deepEqual(
      { findings: checks(lib).length, active: vscode.window.activeTextEditor?.document.uri.fsPath },
      { findings: 0, active: main.fsPath },
      'repairing a closed import during cleanup must suppress both markers and navigation',
    );
    writeFileSync(lib.fsPath, source);
    const imported = await vscode.workspace.openTextDocument(lib);
    await vscode.commands.executeCommand('spock.checkModel');
    assert.equal(checks(lib).length, 1);
    assert.equal(diagnostic.code, 'check.invariant_false');
    assert.equal(imported.getText(diagnostic.range), 'ok');
    assert.equal(diagnostic.range.start.line, 4);
    await vscode.commands.executeCommand('spock.counterexampleNext');
    const editor = vscode.window.activeTextEditor;
    assert.equal(editor?.document.uri.fsPath, lib.fsPath);
    assert(editor && diagnostic.range.isEqual(editor.selection), 'navigation must select the imported declaration');

    const edit = new vscode.WorkspaceEdit();
    edit.insert(lib, imported.positionAt(source.indexOf('> 0') + 1), '=');
    assert(await vscode.workspace.applyEdit(edit));
    await waitFor('an edited import retained a stale marker', () => checks(lib).length === 0);
    await vscode.window.showTextDocument(entry);
    await vscode.commands.executeCommand('spock.checkModel');
    assert.equal(checks(lib).length, 0, 'unsaved import must not receive a disk result');
    assert(await imported.save());
    await vscode.commands.executeCommand('spock.checkModel');
    assert.equal(checks(main).length + checks(lib).length, 0);
    assert(hasLsp(), 'the language server must keep its own diagnostics');
    assert(diagnostics(lib).some(d => d.message === 'independent'));

    const undo = new vscode.WorkspaceEdit();
    const start = imported.positionAt(source.indexOf('> 0') + 1);
    undo.delete(lib, new vscode.Range(start, start.translate(0, 1)));
    assert(await vscode.workspace.applyEdit(undo));
    assert(await imported.save());
    await waitFor('saving the import did not recheck its entry', () => checks(lib).length === 1);
    assert.equal(checks(main).length, 0);
    writeFileSync(join(root, 'verified'), 'ok\n');
  } finally {
    other.dispose();
  }
}

// Hold the real check at its last await, after the publication has been verified.
// With a folder, also require a real watcher event. Standalone files have no such coverage.
async function repairDuringCleanup(lib: vscode.Uri, repaired: string, standalone: boolean): Promise<void> {
  const watcher = standalone ? undefined : vscode.workspace.createFileSystemWatcher('**/*.spock');
  const remove = promises.rm;
  let changed = false;
  try {
    promises.rm = async (path, options) => {
      await remove(path, options);
      if (typeof path !== 'string' || !basename(path).startsWith('spock-check-')) return;
      if (!watcher) {
        writeFileSync(lib.fsPath, repaired);
        changed = true;
        return;
      }
      await new Promise<void>((resolve, reject) => {
        const timer = setTimeout(() => reject(new Error('missing change event for the closed import')), 15000);
        watcher.onDidChange(uri => {
          if (uri.fsPath !== lib.fsPath) return;
          clearTimeout(timer);
          changed = true;
          resolve();
        });
        writeFileSync(lib.fsPath, repaired);
      });
    };
    await vscode.commands.executeCommand('spock.checkModel');
    assert(changed, 'the repair must occur before the command returns');
  } finally {
    promises.rm = remove;
    watcher?.dispose();
  }
}
