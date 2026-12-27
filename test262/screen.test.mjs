import test from "node:test";
import assert from "node:assert/strict";
import { probeNames, screenName, screenRows, screenImports, screenOutput } from "./screen.mjs";

test("probe accepts only distinct names and never arbitrary paths", () => {
  assert.deepEqual(probeNames("probe/ReplayDynamic,stringPosition"), ["ReplayDynamic", "stringPosition"]);
  for (const arg of ["probe/", "probe/X,Y,X", "probe/x/", "probe/x,y,", "probe/x\n", "screen/x"]) {
    assert.throws(() => probeNames(arg));
  }
});

test("manual selection only accepts a profile in the checkout", () => {
  assert.equal(screenName("screen/StringForm"), "StringForm");
  for (const arg of ["", "screen/../foo", "screen/X\n", "Screen/X", "screen/A.lean", "screen/a/b"]) {
    assert.throws(() => screenName(arg));
  }
});

test("source selection excludes assigned paths and mismatched Script metadata", () => {
  const config = { prefixes: ["test/string/"], flags: [], includes: [] };
  const row = { phase: "positive", flags: [], includes: [], features: [] };
  const files = [{}, {}, { phase: "runtime" }, { flags: ["async"] }, { includes: ["x"] },
    { features: ["cross-realm"] }, { path: "test/string2/x.js" }].map((r,i) => ({ ...row, path: "test/string/" + i + ".js", ...r }));
  assert.deepEqual(screenRows(files, config, new Set([files[0].path])), [files[1]]);
});

test("discovery only builds the transitive selector dependencies", () => {
  const deps = { A: "import B\nimport C", B: "import D", C: "import D", D: "import Lean", E: "" };
  assert.deepEqual(screenImports("import A", k => deps[k]), ["D","B","C","A"]);
  assert.throws(() => screenImports("import X", () => "import X"));
});

test("the output has one known decision per input and cannot carry proof receipts", () => {
  const rows = [{ path: "x", modes: ["strict"], sha256: "d", audit: 1 }];
  assert.deepEqual(screenOutput(rows, "selected\n"), [{ path: "x", modes: ["strict"], sha256: "d", status: "selected" }]);
  for (const out of ["", "selected", "lex\nlex\n", "proved\n"]) assert.throws(() => screenOutput(rows, out));
});
