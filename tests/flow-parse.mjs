// Use the installed CLI. Reading the source cannot establish behavior.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const execute = (args, expected) => {
  const out = spawnSync("target/debug/js-proof", ["flow", "parse", ...args], {
    encoding: "utf8", env: {...process.env, LANG:"ja_JP.UTF-8", LC_ALL:"ja_JP.UTF-8"}
  });
  assert.equal(out.error, undefined);
  assert.equal(out.status, expected, out.stderr + out.stdout);
  return out;
};
const at = name => "examples/flow/" + name + ".mjs";
const linked = [at("linked"), "--with", at("ratio"), "--with", at("invoke")];
for (const [args, status, files, functions] of [
  [[at("quotient")], "parsed", 1, 4],
  [linked, "parsed", 3, 3],
  [linked.slice(0, 3), "rejected", 2, null]
]) {
  const ok = status === "parsed";
  const result = JSON.parse(execute([...args, "--json"], ok ? 0 : 2).stdout);
  assert.equal(result.schema, "js-lean.flow-parse/1");
  assert.equal(result.ok, ok);
  assert.equal(result.status, status);
  assert.equal(result.executedTrustedProof, false);
  assert.equal(result.behaviorProved, false);
  assert.equal(result.terminationProved, false);
  assert.equal(result.goal, null);
  assert.deepEqual(result.proofAudit, {});
  assert.ok(result.modelAudit["JsProof.Flow.ParseReport.accept_linked_iff"]);
  assert.equal(result.sources.length, files);
  if (ok) {
    assert.deepEqual(result.coverage, {modules:files, functions});
  } else {
    assert.equal(result.diagnostics[0].code, "flow-link");
    assert.ok(!result.diagnostics[0].primary, "a link error cannot blame the first file");
  }
  console.log("Flow reader", args, status, result.run);
}
const dir = mkdtempSync(join(tmpdir(), "flow-reader-"));
try {
  const path = join(dir, "entry.mjs");
  writeFileSync(path, "// 日本語\r\nexport function id(x) {\r\n  const y;\r\n  return x;\r\n}");
  const {stderr} = execute([path, "--human"], 2);
  assert.ok(stderr.includes(path + ":3:10"));
  assert.ok(stderr.includes("~  const needs an initializer"));
  assert.ok(!stderr.includes("FlowInput.lean"));
  assert.ok(!stderr.includes("counterexample"));
  console.log(stderr);
} finally {
  rmSync(dir, {recursive:true, force:true});
}
