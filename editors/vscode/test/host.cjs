"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const os = require("node:os");
const path = require("node:path");
const { runTests } = require("@vscode/test-electron");

async function main() {
  const root = await fs.mkdtemp(path.join(os.tmpdir(), "js-proof-vscode-"));
  try {
    const folder = path.join(root, "検証 example");
    const binary = path.resolve("target/debug/js-proof");
    await fs.access(binary);
    await fs.cp("examples/npm/failing", folder, { recursive: true });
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
