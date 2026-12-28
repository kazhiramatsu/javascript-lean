// Invoke only after the source and the harness have passed the pinned
// inventory and Lean checks. Each original gets an independent sloppy realm.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { types } from "node:util";
import { createContext, Script } from "node:vm";

const helperDigests = {
  "assert.js": "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48",
  "sta.js": "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35",
  "doneprintHandle.js": "01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add",
};
const digest = s => createHash("sha256").update(s).digest("hex");
const complete = "Test262:AsyncTestComplete";

export const evalMissingThrow = "Expected a SyntaxError to be thrown but no exception was thrown at all";

export function evalDifferences(profile) {
  assert.ok(evalProfile(profile));
  const forms = profile === "asyncEvalParams"
    ? ["func-decl", "func-expr-named", "func-expr-nameless", "meth"]
    : profile === "generatorEvalParams" ? ["gen-func-decl", "gen-func-expr", "gen-meth", "gen-named-func-expr"]
    : ["func-decl", "func-expr", "gen-func-decl", "gen-func-expr-named",
      "gen-func-expr-nameless", "gen-meth", "meth"];
  const prefix = profile === "syncEvalParams" ? "" : "async-";
  const bodies = ["fn-body-cntns-arguments-func-decl", "fn-body-cntns-arguments-lex-bind",
    "fn-body-cntns-arguments-var-bind", "no-pre-existing-arguments-bindings-are-present"];
  const files = [];
  for (const form of forms) for (const body of bodies) for (const suffix of ["", "-and-assign"]) {
    files.push(`test/language/eval-code/direct/${prefix}${form}-${body}-declare-arguments${suffix}.js`);
  }
  return files.sort();
}

export function evalProfile(profile) {
  return profile === "asyncEvalParams" || profile === "generatorEvalParams" || profile === "syncEvalParams";
}

export function evalMetadata(row, profile) {
  assert.ok(evalProfile(profile));
  const asyncClient = profile === "asyncEvalParams";
  const path = row.path;
  assert.deepEqual([row.phase, row.type, row.modes, row.includes], ["positive", null, ["sloppy"], []], path);
  assert.deepEqual(row.features, profile === "syncEvalParams" ? [] : ["globalThis"], path);
  assert.deepEqual(row.flags, asyncClient ? ["generated", "async", "noStrict"] : ["generated", "noStrict"], path);
  assert.deepEqual(row.harness, asyncClient ? ["assert.js", "sta.js", "doneprintHandle.js"] : ["assert.js", "sta.js"], path);
}

export const evalPaths = new Set(["asyncEvalParams", "generatorEvalParams", "syncEvalParams"].flatMap(evalDifferences));

export function observeEvalDifference({ row, source, profile }, harness) {
  const asyncClient = profile === "asyncEvalParams";
  const path = row.path;
  assert.ok(evalDifferences(profile).includes(path), path);
  evalMetadata(row, profile);
  assert.equal(digest(source), row.sha256, path);
  const prints = [];
  const ctx = createContext({ print: msg => prints.push(msg) }, { microtaskMode: "afterEvaluate" });
  const run = script => script.runInContext(ctx, { timeout: 1000 });
  for (const name of row.harness) {
    const helper = harness.get(name);
    assert.equal(digest(helper), helperDigests[name], name);
    run(new Script(helper, { filename: "harness/" + name }));
  }
  assert.equal(run(new Script('"arguments" in globalThis')), false, path);
  const script = new Script(source, { filename: path });
  if (asyncClient) {
    // The original handler chain finishes in this realm's own checkpoint.
    const final = run(script);
    assert.ok(types.isPromise(final), path);
    assert.deepEqual(prints, [complete, complete], path);
    const delivered = [];
    ctx.finalReport = final;
    ctx.reportResult = (ok, v) => delivered.push([ok, v]);
    run(new Script("finalReport.then(v => reportResult(true, v), e => reportResult(false, e))"));
    assert.deepEqual(delivered, [[true, undefined]], path);
    assert.deepEqual(prints, [complete, complete], path);
  } else {
    const error = run(new Script("Test262Error"));
    assert.throws(() => run(script),
      e => e?.constructor === error && e instanceof error && e.message === evalMissingThrow, path);
    assert.deepEqual(prints, [], path);
  }
  assert.equal(run(new Script('"arguments" in globalThis')), false, path);
  return 1;
}
