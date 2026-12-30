import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/strict/primitive-assignment.js",{"sha256":"a4e9618a9e568fac874d615b439f7dba9eb1aacbe275ada5454df3c496ad9ddc","kind":"primitives","probes":24,"profile":"smStrictPutSloppy"}],
  ["test/staging/sm/strict/unbrand-this.js",{"sha256":"bb5c0a9062c934dc03101788d6b4e95870ae43c82c13e5a97e62c4b8eb2b375a","kind":"nullish","probes":2,"profile":"smStrictPut"}],
]);


const exception = Symbol("TypeError");
const perValue = [5, 6, exception, exception, false, false];

function assertions(ctx, path, kind) {
  let n = 0;
  const expected = kind === "nullish" ? [exception, exception]
    : Array.from({ length: 4 }, () => perValue).flat();
  for (const op of ["sameValue", "throws"]) {
    ctx.assert[op] = new Proxy(ctx.assert[op], {
      apply(fn, self, args) {
        assert.equal(args.length, 2, path);
        assert.ok(n < expected.length, path);
        const event = expected[n++];
        if (event === exception) {
          assert.equal(op, "throws", path);
          assert.equal(args[0], ctx.TypeError, path);
          assert.equal(typeof args[1], "function", path);
        } else {
          assert.equal(op, "sameValue", path);
          assert.equal(args[0], event, path);
          assert.equal(args[1], event, path);
        }
        return Reflect.apply(fn, self, args);
      },
    });
  }
  return () => assert.equal(n, expected.length, path);
}

// An independent context observes the receiver and concrete error identity.
// The main execution above uses the pinned, unmodified assertion bodies.
function trace(ctx, path, kind) {
  const controls = new Script("assert").runInContext(ctx, { timeout: 1000 });
  const errors = new Set(), targets = new Set();
  const values = [10, false, "test"];
  let step = 0;
  controls.throws = (ctor, thunk) => {
    assert.equal(ctor, ctx.TypeError, path);
    let error;
    try { Reflect.apply(thunk, undefined, []); } catch (e) { error = e; }
    assert.equal(Object.getPrototypeOf(error), ctor.prototype, path);
    assert.equal(error.constructor, ctor, path);
    assert.ok(!errors.has(error), path);
    errors.add(error);
  };
  if (kind === "primitives") {
    ctx.Reflect.set = new Proxy(ctx.Reflect.set, {
      apply(fn, self, args) {
        assert.equal(args.length, 4, path);
        assert.equal(self, ctx.Reflect, path);
        const [object, key, value, receiver] = args;
        assert.equal(key, "key", path);
        assert.equal(value, 5, path);
        if (step < 3) assert.equal(receiver, values[step], path);
        else assert.equal(typeof receiver, "symbol", path);
        ++step;
        assert.equal(errors.size, 2 * step, path);
        assert.ok(!targets.has(object), path);
        targets.add(object);
        assert.equal(Object.getPrototypeOf(object), ctx.Object.prototype, path);
        assert.equal(Object.isExtensible(object), true, path);
        assert.equal(key in object, false, path);
        const out = Reflect.apply(fn, self, args);
        assert.equal(out, false, path);
        assert.equal(key in object, false, path);
        return out;
      },
    });
  } else {
    ctx.Function.prototype.call = new Proxy(ctx.Function.prototype.call, {
      apply(fn, self, args) {
        if (self !== ctx.strict) return Reflect.apply(fn, self, args);
        assert.equal(args.length, 1, path);
        assert.equal(errors.size, step, path);
        if (step < 2) assert.equal(args[0], [undefined, null][step], path);
        else assert.equal(Object.getPrototypeOf(args[0]), ctx.Object.prototype, path);
        ++step;
        const out = Reflect.apply(fn, self, args);
        assert.equal(step, 3, path);
        assert.equal(out, undefined, path);
        assert.equal(typeof args[0].insert, "function", path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(args[0], "insert"), {
          value: args[0].insert, configurable: true, enumerable: true, writable: true,
        }, path);
        return out;
      },
    });
  }
  return result => {
    assert.equal(result, undefined, path);
    assert.equal(step, kind === "primitives" ? 4 : 3, path);
    assert.equal(errors.size, kind === "primitives" ? 8 : 2, path);
  };
}

function install(ctx, row, mode, spec, source) {
  if (spec.kind === "primitives") assert.equal(mode, "sloppy", row.path);
  const check = assertions(ctx, row.path, spec.kind);
  return result => {
    assert.equal(result, undefined, row.path);
    check();
    instrument(row, mode, spec, source, aux => trace(aux, row.path, spec.kind));
  };
}

const select = profile => new Map([...cases].filter(([, spec]) => spec.profile === profile));
export const smStrictPut = makeObserver(select("smStrictPut"), install);
export const smStrictPutSloppy = makeObserver(select("smStrictPutSloppy"), install);
