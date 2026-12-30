import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/derivedConstructorTDZReturnAliasedTry.js",{"sha256":"43465eec8a1ad24547440b35dd3954eb5446142409eb299c47a428dfb88f1eae","kind":"alias","probes":1,"profile":"smClassCatch"}],
  ["test/staging/sm/class/derivedConstructorTDZReturnTry.js",{"sha256":"172e3261de14be2869427b91f4c0cfec9008fb1bb23d237bdb1c8a6eb4482103","kind":"return","probes":1,"profile":"smClassCatch"}],
]);

function hierarchy(ctx, path) {
  assert.equal("p1" in ctx, false, path);
  const { root, leaf } = new Script("({ root: base, leaf: derived })").runInContext(ctx, { timeout: 1000 });
  assert.equal(Object.getPrototypeOf(leaf), root, path);
  assert.equal(Object.getPrototypeOf(leaf.prototype), root.prototype, path);
  assert.equal(leaf.prototype.constructor, leaf, path);
}

// Separate control only. The primary run uses the standard harness and
// keeps eval unchanged. Merely resolving eval in p1(eval()) is a failure.
function skipped(source, path, mode) {
  const ctx = scriptContext({ codeGeneration: { strings: false, wasm: false } });
  const saved = Object.getOwnPropertyDescriptor(ctx, "eval");
  let reads = 0, calls = 0;
  assert.equal("p1" in ctx, false, path);
  ctx.assert = {
    throws(expected, fn) {
      calls++;
      assert.equal(expected, ctx.ReferenceError, path);
      assert.throws(() => Reflect.apply(fn, undefined, []),
        err => Object.getPrototypeOf(err) === expected.prototype && err.constructor === expected);
    },
  };
  Object.defineProperty(ctx, "eval", {
    configurable: true,
    get() { reads++; return saved.value; },
  });
  try {
    const program = (mode === "strict" ? '"use strict";\n' : "") + source;
    const result = new Script(program, { filename: path }).runInContext(ctx, { timeout: 1000 });
    assert.equal(result, undefined, path);
    assert.equal(reads, 0, path);
    assert.equal(calls, 1, path);
    hierarchy(ctx, path);
  } finally {
    Object.defineProperty(ctx, "eval", saved);
  }
}

export const smClassCatch = makeObserver(cases, (ctx, { path }, mode, spec, source) => {
  assert.equal("p1" in ctx, false, path);
  const observed = observeClassThrows(ctx, path, [ctx.ReferenceError]);
  return result => {
    observed();
    assert.equal(result, undefined, path);
    hierarchy(ctx, path);
    if (spec.kind === "alias") skipped(source, path, mode);
  };
});
