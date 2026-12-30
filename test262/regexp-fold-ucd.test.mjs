import test from "node:test";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { foldingInputs, simpleFolding } from "./regexp-fold-ucd.mjs";

test("common and simple statuses use one scalar without full or Turkic expansion", () => {
  const input = [
    "0049; C; 0069; # Latin upper I",
    "0049; T; 0131;",
    "0130; F; 0069 0307;",
    "0130; T; 0069;",
    "1E9E; F; 0073 0073;",
    "1E9E; S; 00DF;",
    "10400; C; 10428;",
  ].join("\n");
  assert.deepEqual(simpleFolding(input), [[73, [105]], [0x1E9E, [223]], [0x10400, [0x10428]]]);
});

test("reject duplicate keys, expansions, chained folds and invalid scalars", () => {
  for (const input of [
    "0041; C; 0061;\n0041; S; 0061;",
    "0041; C; 0042;\n0042; C; 0062;",
    "0041; C; 0061 0062;",
    "0041; Z; 0061;",
    "0041; S; D800;",
    "110000; C; 0061;",
  ]) assert.throws(() => simpleFolding(input), assert.AssertionError);
});

test("generated Lean artifact and pinned input references are stable", () => {
  const bytes = readFileSync(new URL("../lean/ObjectRegExpFoldData.lean", import.meta.url));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),
    "47ea2cda80ec7c22f2f94dc729798712b4320fffe1666346431dd0d6dbeee0f1");
  for (const [url, hash] of foldingInputs) assert.ok(bytes.includes(url + "\nSHA256 " + hash));
});
