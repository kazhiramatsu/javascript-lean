import test from "node:test";
import assert from "node:assert/strict";
import { probeNames, screenName, screenRows, screenImports, screenBuilds, screenOutput } from "./screen.mjs";

test("probe accepts only distinct names and never arbitrary paths", () => {
  assert.deepEqual(probeNames("probe/Isolate,stringCaseLegacy"), ["Isolate","stringCaseLegacy"]);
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

test("focused probes run the relevant audits including test-only dependencies", () => {
  const files = {
    "test262/Prelude.lean": "import Test262Reflexivity",
    "test262/ReplayNames.lean": "import ReplayBasis\nimport A\nimport B",
    "tests/Names.lean": "import A\nimport B\nimport Helpers\nimport Test262Reflexivity",
    "tests/Extras.lean": "import B",
    "tests/Other.lean": "import C\nimport Test262Reflexivity",
  };
  const modules = { A: "import D", B: "import A", C: "", D: "", Helpers: "import D", Test262Reflexivity: "" };
  const groups = ["Names", "Other", "Extras"].map(name => ({ name }));
  assert.deepEqual(screenBuilds(["Prelude", "ReplayNames"], groups, p => files[p], n => modules[n]), {
    modules: ["Test262Reflexivity", "D", "A", "B", "Helpers"], checks: ["Names", "Extras"],
  });
});

test("the output has one known decision per input and cannot carry proof receipts", () => {
  const rows = [{ path: "x", modes: ["strict"], sha256: "d", audit: 1 }];
  assert.deepEqual(screenOutput(rows, "selected\n"), [{ path: "x", modes: ["strict"], sha256: "d", status: "selected" }]);
  for (const out of ["", "selected", "lex\nlex\n", "proved\n"]) assert.throws(() => screenOutput(rows, out));
});
