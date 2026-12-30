import assert from "node:assert/strict";
import { strictGate } from "./sm-strict-syntax.mjs";

const cases = new Map([
  ["test/staging/sm/strict/15.4.4.11.js",{"sha256":"649840f6a459befe2329d59acce6e0991c9c6080f5c5fd3b04ade20bb1065f79","kind":"sort","probes":2,"profile":"smStrictArray","dynamic":true}],
  ["test/staging/sm/strict/15.4.4.12.js",{"sha256":"37b69be6d3a7118a9f236d1f9d861be74002aafb387a2ad9dc58665c04578c3c","kind":"splice","probes":4,"profile":"smStrictArray","dynamic":true}],
  ["test/staging/sm/strict/15.4.4.13.js",{"sha256":"82d33275fc094e6e94b064d82689e7329d701785bbe85d8c59afeaf3e386f4c3","kind":"unshift","probes":4,"profile":"smStrictArray","dynamic":true}],
  ["test/staging/sm/strict/15.4.4.6.js",{"sha256":"c964ffd5906d954adfe9cc154f0490075cb0ed06ee46841b8352b3be4e35e78c","kind":"pop","probes":2,"profile":"smStrictArray","dynamic":true}],
  ["test/staging/sm/strict/15.4.4.8.js",{"sha256":"1d7260df686de05bc8ef32f27b9069ecf85b552f9561034470e7b8b658a2a534","kind":"reverse","probes":4,"profile":"smStrictArray","dynamic":true}],
  ["test/staging/sm/strict/15.4.4.9.js",{"sha256":"1e8df2726ba08e05742e4fcc434d3c1c6f02b47777169f862d5007f5a6eb5f3e","kind":"shift","probes":4,"profile":"smStrictArray","dynamic":true}],
]);

const gate = strictGate(cases, "smStrictArray");
export const { permitsEval, verifyEval } = gate;

function trial(method, i) {
  const array = i % 2 === 0;
  const sparse = i >= 2;
  const id = array ? "a" : "o";
  const factory = sparse ? id + "gap" : array ? "arr" : "obj";
  const args = method === "splice" ? [0, 1] :
    method === "unshift" ? sparse ? [9] : [40, 50] : [];
  const invoke = array ? "a." + method + "(" + args.join(", ") + ")" :
    "Array.prototype." + method + ".call(" + ["o", ...args].join(", ") + ")";
  const packet = ["splice", "unshift", "pop", "shift"].includes(method);
  const code = "var " + id + " = " + factory + "(); " +
    (packet ? "[" + invoke + ", " + id + "]" : invoke);
  const before = sparse ? [1, 2, , 4] : method === "sort" ? [20, 10, 30] :
    method === "shift" ? [10, 20, 30] : [1, 2, 3];
  const after = method === "unshift" ? sparse ? [1, 2, , 4, 4] : [1, 2, 1, 2, 3] :
    !sparse ? before : method === "reverse" ? [4, 2, , 1] : [2, 2, , 4];
  const fixed = method === "pop" ? 2 : sparse ? method === "unshift" ? 3 : 1 : -1;
  return { array, args, code, before, after, fixed };
}

function contents(value, step, cells, path, prototype) {
  assert.equal(Array.isArray(value), step.array, path);
  assert.equal(Object.getPrototypeOf(value), prototype, path);
  assert.deepEqual(Reflect.ownKeys(value), [...Object.keys(cells), "length"], path);
  const own = Object.getOwnPropertyDescriptor;
  assert.deepEqual(own(value, "length"), {
    value: step.array ? cells.length : step.before.length,
    writable: true, enumerable: !step.array, configurable: !step.array,
  }, path);
  for (const key of Object.keys(cells)) {
    assert.deepEqual(own(value, key), {
      value: cells[key], writable: step.fixed !== -1 || key !== "0",
      enumerable: true, configurable: step.fixed !== Number(key),
    }, path);
  }
}

// Auxiliary realm only. Keep the helper's direct eval and every original
// set/delete intact. At each abrupt return inspect that same receiver.
export const smStrictArray = gate.observer((ctx, { path }, spec) => {
  const A = ctx.Array.prototype, O = ctx.Object.prototype;
  const T = ctx.TypeError, has = ctx.Symbol.hasInstance;
  const objects = new Set(), errors = new Set();
  let row = 0, current = null, phase = "pair", error;
  const method = spec.kind;
  const expect = (from, to) => {
    assert.equal(phase, from, path);
    phase = to;
  };
  A[method] = new Proxy(A[method], {
    apply(fn, value, args) {
      expect("operation", "method");
      assert.deepEqual([...args], current.args, path);
      assert.ok(!objects.has(value), path);
      objects.add(value);
      const proto = current.array ? A : O;
      contents(value, current, current.before, path, proto);
      try {
        Reflect.apply(fn, value, args);
      } catch (cause) {
        assert.equal(Object.getPrototypeOf(cause), T.prototype, path);
        assert.equal(cause.constructor, T, path);
        assert.ok(!errors.has(cause), path);
        errors.add(cause);
        contents(value, current, current.after, path, proto);
        error = cause;
        expect("method", "instanceof");
        throw cause;
      }
      assert.fail(path + ": mutation returned normally");
    },
  });
  Object.defineProperty(T, has, { configurable: true, value: new Proxy(T[has], {
    apply(fn, receiver, args) {
      expect("instanceof", "caught");
      assert.equal(receiver, T, path);
      assert.equal(args.length, 1, path);
      assert.equal(args[0], error, path);
      const hit = Reflect.apply(fn, receiver, args);
      assert.equal(hit, true, path);
      return hit;
    },
  }) });
  ctx.testLenientAndStrict = new Proxy(ctx.testLenientAndStrict, {
    apply(fn, receiver, args) {
      expect("pair", "strict");
      assert.equal(args.length, 3, path);
      current = trial(method, row++);
      const [code, loose, strict] = args;
      assert.equal(code, current.code, path);
      function observed(test, mode, text, next) {
        return new Proxy(test, {
          apply(f, self, argv) {
            expect(mode, "operation");
            assert.equal(argv.length, 1, path);
            assert.equal(argv[0], text, path);
            const reply = Reflect.apply(f, self, argv);
            expect("caught", next);
            assert.equal(reply, true, path);
            return reply;
          },
        });
      }
      const result = Reflect.apply(fn, receiver, [code,
        observed(loose, "loose", code, "done"),
        observed(strict, "strict", "'use strict'; " + code, "loose"),
      ]);
      expect("done", "pair");
      assert.equal(result, true, path);
      return result;
    },
  });
  return result => {
    assert.equal(result, undefined, path);
    assert.equal(phase, "pair", path);
    assert.equal(row, spec.probes, path);
    assert.equal(objects.size, row * 2, path);
    assert.equal(errors.size, row * 2, path);
  };
});
