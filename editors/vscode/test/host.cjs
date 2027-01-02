"use strict";
const assert = require("node:assert/strict");
const { createHash } = require("node:crypto");
const fs = require("node:fs/promises");
const os = require("node:os");
const path = require("node:path");
const { runTests } = require("@vscode/test-electron");
const { parsePlan, parseResult, allowed, current } = require("../inputs.cjs");

async function prepareReader(folder) {
  const file = path.join(folder, "broken.js");
  const text = "// 日本語\r\nexport function id(x) {\r\n  /*😀*/ const y;\r\n  return x;\r\n}";
  await fs.writeFile(file, text);
  await fs.copyFile("examples/flow/identity.mjs", path.join(folder, "identity.mjs"));
  const request = parsePlan(file, folder);
  assert.deepEqual(request.args, ["flow", "parse", file]);
  assert.equal(allowed(request, file), true);
  assert.equal(allowed(request, file + ".contract.json"), false);
  assert.equal(request.relevant(path.join(folder, "identity.mjs")), false);
  assert.throws(() => parsePlan(path.join(folder, "proof.lean"), folder));
  assert.throws(() => parsePlan(path.join(folder, "..", "outside.js"), folder));

  const source = { module: "broken.js", sourceBytes: Buffer.byteLength(text),
    sourceSha256: createHash("sha256").update(text).digest("hex") };
  const rejected = {
    schema: "js-lean.flow-parse/1", profile: "flow-reader-v1", command: "parse",
    mode: "strict-module", module: source.module, sources: [source], goal: null,
    executedTrustedProof: false, behaviorProved: false, prefixSafetyProved: false,
    terminationProved: false, status: "rejected", ok: false,
    diagnostics: [{ kind: "unsupported", code: "flow-syntax", message: "Flow could not parse this JavaScript" }]
  };
  assert.equal(parseResult(2, rejected), true);
  assert.equal(parseResult(2, { ...rejected, status: "unknown", sources: undefined }), true);
  assert.equal(parseResult(1, rejected), false);
  assert.equal(parseResult(2, { ...rejected, executedTrustedProof: true }), false);
  const accepted = { ...rejected, ok: true, status: "parsed", diagnostics: [],
    coverage: { modules: 1, functions: 1 } };
  assert.equal(parseResult(0, accepted), true);
  assert.equal(parseResult(0, { ...accepted, status: "proved" }), false);
  assert.equal(parseResult(0, { ...accepted, behaviorProved: true }), false);
  assert.equal(parseResult(0, { ...accepted, coverage: { modules: 2, functions: 1 } }), false);
  assert.equal(await current(request, rejected), true);
  assert.equal(await current(request, { ...rejected, sources: [] }), false);
  assert.equal(await current(request, { ...rejected, sources: [source, source] }), false);
  // A same-length edit must invalidate even a failed parse.
  await fs.writeFile(file, text.replace("const y", "const z"));
  assert.equal(await current(request, rejected), false);
  await fs.writeFile(file, text);
}

async function main() {
  const root = await fs.mkdtemp(path.join(os.tmpdir(), "js-proof-vscode-"));
  try {
    const folder = path.join(root, "検証 example");
    const binary = path.resolve("target/debug/js-proof");
    await fs.access(binary);
    await fs.cp("examples/npm/failing", folder, { recursive: true });
    await prepareReader(folder);
    await fs.cp("examples/npm/guarded", path.join(folder, "guarded"), { recursive: true });
    await fs.cp("examples/esm/contracts", path.join(folder, "linked"), { recursive: true });
    await fs.cp("examples/npm/quote", path.join(folder, "quote"), { recursive: true });
    const quote = await fs.readFile("examples/npm/emitted/quote-renamed.mjs", "utf8");
    const changed = quote.replace("return s - 4n", "return o - 4n");
    assert.notEqual(changed, quote);
    await fs.writeFile(path.join(folder, "quote-renamed.mjs"), quote);
    await fs.writeFile(path.join(folder, "quote-changed.mjs"), changed);
    const sub = path.join(folder, "guarded", "src", "share.mjs");
    const original = await fs.readFile(sub, "utf8");
    assert.ok(original.includes("x && divide(x)"));
    await fs.writeFile(sub, original.replace("x && divide(x)", "divide(x)"));
    await runTests({
      version: "1.105.1",
      extensionDevelopmentPath: path.resolve("editors/vscode"),
      extensionTestsPath: path.resolve("editors/vscode/test/suite.cjs"),
      extensionTestsEnv: { JS_PROOF_TEST_EXECUTABLE: binary },
      launchArgs: [folder, "--disable-extensions", "--disable-workspace-trust", "--disable-gpu",
        "--skip-welcome", "--skip-release-notes", "--user-data-dir=" + path.join(root, "profile")]
    });
  } finally {
    await fs.rm(root, { recursive: true, force: true });
  }
}
main().catch(err => { console.error(err); process.exitCode = 1; });
