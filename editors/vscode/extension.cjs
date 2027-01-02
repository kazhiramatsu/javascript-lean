"use strict";
const vscode = require("vscode");
const { execFile } = require("node:child_process");
const path = require("node:path");
const { parsePlan, parseResult, plan, routes, compare, allowed, current } = require("./inputs.cjs");

const name = "javascript-lean";
const { workspace, window, commands, languages, Uri, DiagnosticSeverity } = vscode;

function range(request, mark) {
  if (!mark || !allowed(request, mark.file)) return;
  if (request.parseOnly && (mark.origin !== "source" || mark.module !== path.basename(request.active))) return;
  const numbers = [mark.line, mark.column, mark.endLine, mark.endColumn];
  if (!numbers.every(x => Number.isSafeInteger(x) && x > 0)) return;
  if (mark.endLine < mark.line ||
      (mark.line === mark.endLine && mark.endColumn < mark.column)) return;
  return new vscode.Location(Uri.file(mark.file), new vscode.Range(...numbers.map(x => x - 1)));
}

function describe(item) {
  return [item.message, item.label, ...(item.notes || []), item.help].filter(Boolean).join("\n");
}

function publish(collection, request, issues) {
  const entries = new Map();
  function add(at, d) {
    const key = at.uri.toString();
    if (!entries.has(key)) entries.set(key, [at.uri, []]);
    entries.get(key)[1].push(d);
  }
  const unlocated = [];
  for (const item of issues) {
    const at = range(request, item.primary);
    if (!at) {
      unlocated.push(describe(item));
      continue;
    }
    const severity = !request.parseOnly && (item.kind === "counterexample" || item.kind === "input")
      ? DiagnosticSeverity.Error : DiagnosticSeverity.Warning;
    const d = new vscode.Diagnostic(at.range, describe(item), severity);
    d.source = name;
    d.code = item.code;
    if (request.parseOnly) {
      const doc = workspace.textDocuments.find(doc => doc.uri.toString() === at.uri.toString());
      if (item.code === "flow-syntax" && doc?.getText(at.range) === "import") {
        d.message += "\nThis command reads one file. For named imports, run js-proof flow parse with --with for each sibling module.";
      }
      add(at, d);
      continue;
    }
    const other = range(request, item.related);
    if (other) {
      const label = item.primary.origin === "emitted" ? "Corresponding code in the package"
        : item.code === "postcondition" ? "Expected result"
        : item.code === "call-precondition" ? "Required precondition" : "Declared here";
      d.relatedInformation = [new vscode.DiagnosticRelatedInformation(other, label)];
      // The related code may be correct. Mark it as a reference.
      const note = new vscode.Diagnostic(other.range, label + "\n" + item.message, DiagnosticSeverity.Information);
      note.source = name;
      note.code = item.code;
      note.relatedInformation = [new vscode.DiagnosticRelatedInformation(at, item.message)];
      add(other, note);
    }
    for (const call of item.callers || []) {
      const origin = range(request, call.location);
      if (origin && typeof call.label === "string") {
        d.relatedInformation ??= [];
        d.relatedInformation.push(new vscode.DiagnosticRelatedInformation(origin, call.label));
      }
    }
    add(at, d);
  }
  collection.set([...entries.values()]);
  if (unlocated.length) void window.showWarningMessage(unlocated.join("\n"));
}

function run(executable, request, signal) {
  return new Promise((resolve, reject) => {
    const options = {
      encoding: "utf8", windowsHide: true, maxBuffer: 16 * 1024 * 1024,
      timeout: 600000, signal, shell: false,
      env: { ...process.env, LEAN_NUM_THREADS: "1", RUST_TEST_THREADS: "1" }
    };
    execFile(executable, [...request.args, "--json"], options, (error, text) => {
      const code = error ? error.code : 0;
      if (code === "ENOENT") {
        reject(Error("Set javascript-lean.executable to the absolute path of js-proof."));
        return;
      }
      try {
        const result = JSON.parse(text);
        const valid = request.parseOnly ? parseResult(code, result)
          : (code === 0 && result.ok === true) || ([1, 2].includes(code) && result.diagnostics?.length);
        if (!valid) throw Error();
        resolve({ code, result });
      } catch {
        reject(Error("Could not read the js-proof result. Check the js-proof version and the Lean toolchain."));
      }
    });
  });
}

async function selectOutput(request, folder, output) {
  const paths = await routes(request);
  const subpath = paths.length === 1 ? paths[0] : await window.showQuickPick(paths, {
    title: "Choose a public package subpath to compare"
  });
  if (!subpath) return;
  if (!output) {
    const picked = await window.showOpenDialog({
      title: "Select the emitted JavaScript file for " + subpath, defaultUri: folder,
      filters: { JavaScript: ["js", "mjs"] }, canSelectFiles: true,
      canSelectFolders: false, canSelectMany: false, openLabel: "Compare"
    });
    if (!picked?.length) return;
    output = picked[0];
  }
  if (output.scheme !== "file") throw Error("Choose a local output file.");
  return compare(request, folder.fsPath, output.fsPath, subpath);
}

function activate(context) {
  const collection = languages.createDiagnosticCollection(name);
  let epoch = 0;
  let session;

  function clear() {
    epoch++;
    collection.clear();
    session?.cancel.abort();
    session?.watchers.forEach(w => w.dispose());
    session = undefined;
  }
  function changed(uri) {
    if (uri.scheme === "file" && session?.request.relevant(uri.fsPath)) clear();
  }
  function dirty(request) {
    return workspace.textDocuments.some(d => d.isDirty && d.uri.scheme === "file" && request.relevant(d.uri.fsPath));
  }
  async function check(mode, output) {
    const config = workspace.getConfiguration(name);
    const uri = window.activeTextEditor?.document.uri;
    const folder = uri && workspace.getWorkspaceFolder(uri);
    if (!workspace.isTrusted || !folder || uri?.scheme !== "file") {
      void window.showWarningMessage("Open a file in a trusted local workspace folder.");
      return;
    }
    clear();
    const id = epoch;
    try {
      let request = mode === "parse" ? parsePlan(uri.fsPath, folder.uri.fsPath)
        : await plan(uri.fsPath, folder.uri.fsPath, mode !== "file");
      if (epoch !== id) return;
      if (mode === "compare") {
        request = await selectOutput(request, folder.uri, output);
        if (!request || epoch !== id) return;
      }
      const executable = config.get("executable", "js-proof");
      if (executable !== "js-proof" && !path.isAbsolute(executable)) {
        throw Error("Use an absolute path for javascript-lean.executable.");
      }
      if (dirty(request)) {
        void window.showWarningMessage(request.parseOnly ? "Save the JavaScript file before parsing."
          : "Save the files and their contracts before checking.");
        return;
      }
      const cancel = new AbortController();
      const watchers = [];
      session = { request, cancel, watchers };
      const watch = (root, glob) => {
        const watcher = workspace.createFileSystemWatcher(new vscode.RelativePattern(root, glob));
        watchers.push(watcher);
        watcher.onDidChange(changed);
        watcher.onDidDelete(changed);
        watcher.onDidCreate(changed);
      };
      watch(request.root, request.manifest ? "**/*" : "*");
      if (request.emitted) watch(path.dirname(request.emitted), "*");
      const response = await window.withProgress({
        title: request.parseOnly ? "Parsing one JavaScript module with Flow" : "Checking JavaScript contracts",
        location: vscode.ProgressLocation.Notification, cancellable: true
      }, async (_, token) => {
        const cancelRun = token.onCancellationRequested(() => { if (id === epoch) clear(); });
        try {
          return await run(executable, request, cancel.signal);
        } finally {
          cancelRun.dispose();
        }
      });
      if (epoch !== id) return;
      // An input or tool failure can precede receipt generation. Parsed
      // and rejected modules must both identify the exact source bytes.
      const { code, result } = response;
      const early = request.parseOnly ? result.status === "unknown" && !result.sources
        : code === 2 && !result.inputs?.length;
      const matches = early || await current(request, result);
      if (epoch !== id) return;
      if (!matches || dirty(request)) {
        clear();
        void window.showWarningMessage("The inputs changed. Save and check again.");
        return;
      }
      if (request.parseOnly && result.status === "unknown") {
        void window.showWarningMessage("Flow could not finish parsing this file.\n" +
          result.diagnostics.map(describe).join("\n"));
      } else if (request.parseOnly && code === 0) {
        void window.showInformationMessage("Flow parsed this strict module. No JavaScript behavior was proved.");
      } else if (code === 0) {
        void window.showInformationMessage(request.emitted
          ? "JavaScript contracts proved. The emitted module matches " + request.subpath + "."
          : "JavaScript contracts proved.");
      } else {
        publish(collection, request, result.diagnostics);
      }
      return code;
    } catch (error) {
      if (id === epoch) {
        clear();
        void window.showErrorMessage(error.message);
      }
    }
  }
  context.subscriptions.push(
    collection, { dispose: clear },
    workspace.onDidChangeTextDocument(event => {
      if (event.contentChanges.length) changed(event.document.uri);
    }),
    commands.registerCommand(name + ".parse", () => check("parse")),
    commands.registerCommand(name + ".verify", () => check("file")),
    commands.registerCommand(name + ".verifyPackage", () => check("package")),
    commands.registerCommand(name + ".compare", output => check("compare", output)),
    commands.registerCommand(name + ".clear", clear)
  );
}

module.exports = { activate };
