import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/newTargetBound.js",{"sha256":"6e7fd2aa6bd524b9945f027d326b6d54bd3c44e6ecf54a8fc193dc81b59fab30","kind":"bound","probes":1100,"profile":"smTargetCall","repeat":550}],
  ["test/staging/sm/class/newTargetDirectInvoke.js",{"sha256":"aaaaa6da9be7c14259793b321ae14d490223808eeb9d35fef1f43229484d5bf7","kind":"direct","probes":1200,"profile":"smTargetCallDynamic","repeat":100,"dynamic":true}],
]);


const gate = pinned(cases, new Map([
  ["smTargetCallDynamic", { flags: [], modes: ["sloppy", "strict"] }]
]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smTargetCallDynamic") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

// The fresh monitor realm supplies its own arrays. Inspect each value
// and final done result before handing control to the function body.
export function spreads(ctx, path, input) {
  const proto = ctx.Array.prototype, key = ctx.Symbol.iterator;
  const original = proto[key], arrays = new Set(), results = new Set();
  let state = "idle";
  proto[key] = new Proxy(original, {
    apply(fn, receiver, args) {
      assert.equal(state, "idle", path);
      const expected = input();
      assert.ok(expected, path);
      assert.equal(args.length, 0, path);
      assert.equal(Object.getPrototypeOf(receiver), proto, path);
      assert.ok(!arrays.has(receiver), path);
      arrays.add(receiver);
      assert.equal(receiver.length, expected.length, path);
      for (let i = 0; i < expected.length; i++) {
        assert.equal(Object.hasOwn(receiver, i), true, path);
        assert.equal(receiver[i], expected[i], path);
      }
      const it = Reflect.apply(fn, receiver, args);
      let index = 0;
      state = "pulling";
      Object.defineProperty(it, "next", {
        value: new Proxy(it.next, {
          apply(next, self, argv) {
            assert.equal(state, "pulling", path);
            assert.equal(self, it, path);
            assert.equal(argv.length, 0, path);
            const result = Reflect.apply(next, self, argv);
            assert.equal(Object.getPrototypeOf(result), ctx.Object.prototype, path);
            assert.ok(!results.has(result), path);
            results.add(result);
            const done = index === expected.length;
            assert.equal(result.done, done, path);
            assert.equal(result.value, done ? undefined : expected[index], path);
            if (done) state = "completed";
            index++;
            return result;
          }
        })
      });
      return it;
    }
  });
  return {
    beforeCall(expected) {
      assert.equal(state, expected ? "completed" : "idle", path);
      state = "idle";
    },
    finish(n, pulls) {
      proto[key] = original;
      assert.equal(state, "idle", path);
      assert.equal(arrays.size, n, path);
      assert.equal(results.size, pulls, path);
    }
  };
}

function install(ctx, row, mode, spec, source) {
  const { path } = row, direct = spec.kind === "direct";
  if (direct) gate.requireSource(row, spec, source);
  const target = () => direct ? ctx.assertNewTarget : ctx.boundTarget;
  const original = ctx.Function;
  let seen = 0;
  const expected = () => seen < spec.probes / 2 ? undefined : target();
  const phase = () => Math.floor(seen / spec.repeat) % 6;
  const spread = direct ? spreads(ctx, path, () => phase() < 3 ? null :
    [expected(), null, 1].slice(0, phase() - 2)) : undefined;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(self, ctx.assert, path);
      assert.equal(args.length, 2, path);
      assert.equal(typeof target(), "function", path);
      assert.equal(args[0], expected(), path);
      assert.equal(args[1], expected(), path);
      spread?.beforeCall(phase() >= 3);
      seen++;
      const result = Reflect.apply(fn, self, args);
      assert.equal(result, undefined, path);
      return result;
    }
  });
  return result => {
    spread?.finish(600, 1800);
    assert.equal(seen, spec.probes, path);
    assert.equal(ctx.Function, original, path);
    assert.equal(target().length, direct ? 2 : 1, path);
    assert.equal(Object.getPrototypeOf(target()), original.prototype, path);
    assert.equal(Object.getPrototypeOf(result), target().prototype, path);
    assert.equal(result.constructor, target(), path);
    assert.equal(Reflect.ownKeys(result).length, 0, path);
    if (direct) {
      assert.equal(ctx.func.name, "anonymous", path);
      assert.equal(ctx.func.length, 0, path);
      assert.equal(Object.getPrototypeOf(ctx.func), original.prototype, path);
    } else {
      const pair = new Script("[bound, TEST_ITERATIONS]").runInContext(ctx, {timeout: 1000});
      assert.equal(pair.length, 2, path);
      assert.equal(pair[1], spec.repeat, path);
      assert.notEqual(pair[0], target(), path);
      assert.equal(pair[0].name, "bound boundTarget", path);
      assert.equal(pair[0].length, 1, path);
      assert.equal(Object.hasOwn(pair[0], "prototype"), false, path);
      assert.equal(Object.getPrototypeOf(pair[0]), original.prototype, path);
      assert.equal(result instanceof pair[0], true, path);
    }
  };
}
const forProfile = name => makeObserver(new Map([...cases].filter(([, r]) =>
  r.profile === name)), install);
export const smTargetCall = forProfile("smTargetCall");
export const smTargetCallDynamic = forProfile("smTargetCallDynamic");
