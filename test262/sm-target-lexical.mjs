import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned } from "./function-checked.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/newTargetArrow.js",{"sha256":"ca142664ab87b5b1d76992c30b3f8920808f52eb546b577fff9bc5567764a06b","kind":"escape","probes":3301,"profile":"smTargetLexical","dynamic":true,"count":550}],
  ["test/staging/sm/class/newTargetEval.js",{"sha256":"1044a33b25d8edc7cbffa85fb77c3a16ba3f5fb59f36abc504ea5fca7d26491c","kind":"evaluate","probes":4403,"profile":"smTargetLexical","dynamic":true,"count":550}],
  ["test/staging/sm/class/newTargetGenerators.js",{"sha256":"c9dba814f7b1e6f770c370fa8b9076e644a3c4f05ad8573580aa3bc49a39070c","kind":"yield","probes":100,"profile":"smTargetLexical","dynamic":true,"count":25}],
]);

const gate = pinned(cases, new Map([
  ["smTargetLexical", { flags: [], modes: ["sloppy", "strict"] }]
]));

export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);

export function verifyEval(row, profile, harness) {
  if (profile !== "smTargetLexical") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

// Only the supplemental realm is instrumented. In particular the direct
// eval sites keep their original references to this realm's intrinsic.
export const smTargetLexical = makeObserver(cases, (ctx, row, mode, spec, source) => {
  const { path } = row;
  gate.requireSource(row, spec, source);
  const generating = spec.kind === "yield";
  const evaluating = spec.kind === "evaluate";
  const intrinsic = ctx.eval, original = ctx.Function, syntax = ctx.SyntaxError;
  const execute = s => new Script(s).runInContext(ctx, { timeout: 1000 });
  const errors = new Set(), iterators = new Set(), replies = new Set(), arrows = new Set();
  const width = spec.kind === "escape" ? 3 : 4;
  const expectedFailures = generating ? 0 : evaluating ? 3 : 1;
  let comparisons = 0, failures = 0, resuming = false;
  const caught = observeClassThrows(ctx, path, generating ? [] : [syntax], callback => {
    assert.equal(callback.length, 0, path);
    assert.equal(Object.hasOwn(callback, "prototype"), false, path);
    assert.equal(Object.getPrototypeOf(callback), original.prototype, path);
    assert.equal(failures++, evaluating ? 1 : 0, path);
    assert.equal(comparisons, 0, path);
  });
  const restore = [];
  if (evaluating) {
    const key = ctx.Symbol.hasInstance;
    assert.equal(Object.hasOwn(syntax, key), false, path);
    Object.defineProperty(syntax, key, { configurable: true,
      value: new Proxy(syntax[key], {
        apply(fn, self, args) {
          assert.equal(self, syntax, path);
          assert.equal(args.length, 1, path);
          const [error] = args;
          assert.equal(error.constructor, syntax, path);
          assert.equal(Object.getPrototypeOf(error), syntax.prototype, path);
          assert.ok(!errors.has(error), path);
          assert.equal(comparisons, 0, path);
          assert.equal(failures++, 2 * errors.size, path);
          errors.add(error);
          const answer = Reflect.apply(fn, self, args);
          assert.equal(answer, true, path);
          return answer;
        }
      })
    });
    restore.push(() => assert.equal(Reflect.deleteProperty(syntax, key), true, path));
  }
  if (generating) {
    const proto = execute("Object.getPrototypeOf((function*(){}).prototype)");
    const descriptor = Object.getOwnPropertyDescriptor(proto, "next");
    Object.defineProperty(proto, "next", { ...descriptor, value: new Proxy(descriptor.value, {
      apply(fn, receiver, args) {
        assert.equal(resuming, false, path);
        assert.equal(args.length, 0, path);
        assert.equal(comparisons, iterators.size * width, path);
        assert.equal(Object.getPrototypeOf(receiver), ctx.generatorNewTarget.prototype, path);
        assert.ok(!iterators.has(receiver), path);
        iterators.add(receiver);
        resuming = true;
        let reply;
        try { reply = Reflect.apply(fn, receiver, args); } finally { resuming = false; }
        assert.equal(comparisons, iterators.size * width - 1, path);
        assert.ok(!replies.has(reply), path);
        replies.add(reply);
        assert.equal(Object.getPrototypeOf(reply), ctx.Object.prototype, path);
        assert.equal(reply.done, false, path);
        const arrow = reply.value;
        assert.equal(typeof arrow, "function", path);
        assert.equal(arrow.length, 0, path);
        assert.equal(Object.getPrototypeOf(arrow), original.prototype, path);
        assert.equal(Object.hasOwn(arrow, "prototype"), false, path);
        assert.ok(!arrows.has(arrow), path);
        arrows.add(arrow);
        return reply;
      }
    }) });
    restore.push(() => Object.defineProperty(proto, "next", descriptor));
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(failures, expectedFailures, path);
      assert.equal(ctx.eval, intrinsic, path);
      assert.equal(ctx.Function, original, path);
      if (generating) assert.equal(resuming, comparisons % width < 3, path);
      const expected = !generating && comparisons >= width * spec.count ? ctx.assertNewTarget : undefined;
      assert.equal(args[0], expected, path);
      assert.equal(args[1], expected, path);
      const answer = Reflect.apply(fn, self, args);
      assert.equal(answer, undefined, path);
      comparisons++;
      return answer;
    }
  });
  return result => {
    try {
      caught();
      assert.equal(failures, expectedFailures, path);
      assert.equal(errors.size, evaluating ? 2 : 0, path);
      assert.equal(comparisons + failures, spec.probes, path);
      assert.equal(execute("ITERATIONS"), spec.count, path);
      assert.equal(iterators.size, generating ? spec.count : 0, path);
      assert.equal(replies.size, iterators.size, path);
      assert.equal(arrows.size, iterators.size, path);
      const fn = generating ? ctx.generatorNewTarget : ctx.assertNewTarget;
      assert.equal(typeof fn, "function", path);
      assert.equal(fn.length, 1, path);
      if (evaluating) {
        assert.equal(execute("ieval"), intrinsic, path);
        assert.equal(Object.getPrototypeOf(result), fn.prototype, path);
        assert.equal(Reflect.ownKeys(result).length, 0, path);
      } else {
        assert.equal(result, undefined, path);
      }
    } finally {
      for (const undo of restore.reverse()) undo();
    }
  };
});
