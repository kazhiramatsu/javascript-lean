"use strict";
const assert = require("node:assert/strict");
const vscode = require("vscode");

async function run() {
  const { languages, workspace, window, commands, DiagnosticSeverity, ConfigurationTarget } = vscode;
  const config = workspace.getConfiguration("javascript-lean");
  await config.update("executable", process.env.JS_PROOF_TEST_EXECUTABLE, ConfigurationTarget.Global);
  const open = (file) => workspace.openTextDocument(vscode.Uri.joinPath(workspace.workspaceFolders[0].uri, file));
  const results = uri => languages.getDiagnostics(uri).filter(d => d.source === "javascript-lean");
  const check = async (file, command, expression, contract, callers = []) => {
    const doc = await open(file);
    const spec = await open(contract);
    await window.showTextDocument(doc);
    const code = await commands.executeCommand("javascript-lean." + command);
    assert.equal(code, 1, "The live verifier must return a checked counterexample");
    const primary = results(doc.uri);
    assert.equal(primary.length, 1);
    const [error] = primary;
    assert.equal(error.severity, DiagnosticSeverity.Error);
    assert.equal(error.code, "call-precondition");
    assert.ok(error.message.includes("0n") && error.message.includes("requires x !== 0n"));
    assert.equal(doc.getText(error.range), expression);
    assert.equal(error.relatedInformation.length, 1 + callers.length);
    for (const [index, [source, call, label]] of callers.entries()) {
      const from = await open(source);
      const link = error.relatedInformation[1 + index];
      assert.equal(link.location.uri.fsPath, from.uri.fsPath);
      assert.equal(link.message, label);
      assert.equal(from.getText(link.location.range), call);
      assert.deepEqual(results(from.uri), [], "A calling function should not get a second error");
      console.log("Checked a caller reference", source, call, label);
    }
    const other = error.relatedInformation[0].location;
    assert.equal(other.uri.fsPath, spec.uri.fsPath);
    assert.deepEqual(JSON.parse(spec.getText(other.range)), ["ne", "$x", "0n"]);
    const [note] = results(spec.uri);
    assert.equal(note.severity, DiagnosticSeverity.Information);
    assert.ok(note.range.isEqual(other.range));
    console.log("Checked editor ranges", file, error.range, expression, contract, other.range);
    return { doc, spec, error };
  };
  const first = await check("calls.mjs", "verify", "divide(x)", "calls.contract.json");
  assert.equal(first.error.range.start.line, 5);
  assert.equal(first.error.range.start.character, 22);
  const edit = new vscode.WorkspaceEdit();
  edit.insert(first.doc.uri, new vscode.Position(0, 0), "// edit\n");
  assert.equal(await workspace.applyEdit(edit), true);
  assert.deepEqual(results(first.doc.uri), []);
  assert.deepEqual(results(first.spec.uri), []);
  const second = await check("guarded/src/share.mjs", "verifyPackage", "divide(x)",
    "guarded/internal/math.mjs.contract.json",
    [["guarded/index.js", "perShare(x)", "called from split"]]);
  const change = new vscode.WorkspaceEdit();
  change.insert(second.spec.uri, new vscode.Position(0, 0), " ");
  assert.equal(await workspace.applyEdit(change), true);
  assert.deepEqual(results(second.doc.uri), []);
  assert.deepEqual(results(second.spec.uri), []);
  const guarded = await open("linked/batch.mjs");
  await window.showTextDocument(guarded);
  assert.equal(await commands.executeCommand("javascript-lean.verify"), 0,
    "A map entry through an alias and a guarded callback must verify");
  assert.deepEqual(results(guarded.uri), []);
  const mapped = await check("linked/unsafe-batch.mjs", "verify", "xs.map(quotient)",
    "linked/math.spec.json");
  assert.ok(mapped.error.message.includes("array element [0] is 0n"));
  assert.equal(mapped.error.range.start.line, 3);
  assert.equal(mapped.error.range.start.character, 9);
  assert.equal(mapped.error.relatedInformation[0].location.range.start.line, 8);
  const callback = await open("linked/math.mjs");
  const changeCallback = new vscode.WorkspaceEdit();
  changeCallback.insert(callback.uri, new vscode.Position(0, 0), " ");
  assert.equal(await workspace.applyEdit(changeCallback), true);
  assert.deepEqual(results(mapped.doc.uri), []);
  assert.deepEqual(results(mapped.spec.uri), []);
  console.log("Editing source or contract clears both sides, including imported callbacks");

  const input = await open("quote/index.js");
  const renamed = await open("quote-renamed.mjs");
  const different = await open("quote-changed.mjs");
  await window.showTextDocument(input);
  const compare = file => commands.executeCommand("javascript-lean.compare", file.uri);
  assert.equal(await compare(renamed), 0, "Consistent renaming must verify");
  assert.deepEqual(results(input.uri), []);
  assert.equal(await compare(different), 2, "A failed comparison is inconclusive");
  const [warning] = results(different.uri);
  assert.equal(warning.code, "program-mismatch");
  assert.equal(warning.severity, DiagnosticSeverity.Warning);
  assert.equal(different.getText(warning.range), "o");
  assert.equal(warning.range.start.line, 6);
  assert.ok(warning.message.includes("expected variable s (source gross), found variable o"));
  const [original] = warning.relatedInformation;
  assert.equal(original.message, "Corresponding code in the package");
  assert.equal(original.location.uri.fsPath, input.uri.fsPath);
  assert.equal(input.getText(original.location.range), "gross");
  const [link] = results(input.uri);
  assert.equal(link.severity, DiagnosticSeverity.Information);
  assert.ok(link.range.isEqual(original.location.range));
  const repair = new vscode.WorkspaceEdit();
  repair.replace(different.uri, warning.range, "s");
  assert.equal(await workspace.applyEdit(repair), true);
  assert.deepEqual(results(different.uri), []);
  assert.deepEqual(results(input.uri), []);
  console.log("Checked emitted identifier and original binding", warning.range, original.location.range);

  const parse = () => commands.executeCommand("javascript-lean.parse");
  const identity = await open("identity.mjs");
  await window.showTextDocument(identity);
  assert.equal(await parse(), 0, "A saved Flow module needs no contract or proof");
  assert.deepEqual(results(identity.uri), []);
  const broken = await open("broken.js");
  await window.showTextDocument(broken);
  assert.deepEqual(results(broken.uri), [], "Opening a module does not trigger a check");
  assert.equal(await parse(), 2);
  const errors = results(broken.uri);
  assert.equal(errors.length, 1);
  const [syntax] = errors;
  assert.equal(syntax.code, "flow-syntax");
  assert.equal(syntax.severity, DiagnosticSeverity.Warning);
  assert.match(syntax.message, /Flow could not parse this JavaScript/);
  assert.match(syntax.message, /const needs an initializer/);
  assert.equal(syntax.range.start.line, 2);
  assert.equal(syntax.range.start.character, broken.lineAt(2).text.indexOf(";"));
  assert.equal(broken.getText(syntax.range), ";");
  const fix = new vscode.WorkspaceEdit();
  fix.insert(broken.uri, syntax.range.start, " = x");
  assert.equal(await workspace.applyEdit(fix), true);
  assert.deepEqual(results(broken.uri), []);
  assert.equal(await parse(), undefined, "A dirty file must not be parsed from stale disk contents");

  // An adjacent .spec.json and an imported sibling do not change the command.
  const importing = await open("linked/entry.mjs");
  await window.showTextDocument(importing);
  assert.equal(await parse(), 2);
  const [single] = results(importing.uri);
  assert.equal(single.severity, DiagnosticSeverity.Warning);
  assert.equal(importing.getText(single.range), "import");
  assert.match(single.message, /--with/);
  assert.deepEqual(results(callback.uri), []);
  await commands.executeCommand("javascript-lean.clear");
  assert.deepEqual(results(importing.uri), []);
  console.log("Checked the single-module Flow reader and UTF-16 warning range", syntax.range);
}

module.exports = { run };
