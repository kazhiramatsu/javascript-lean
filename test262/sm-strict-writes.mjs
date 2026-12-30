import assert from "node:assert/strict";
import { strictGate } from "./sm-strict-syntax.mjs";

const cases = new Map([
  ["test/staging/sm/strict/15.5.5.1.js",{"sha256":"3dd6af370172474ad4edbe32e6d4f4e2d384598dbb80f97852ee7504a2082c8f","kind":"length","probes":4,"profile":"smStrictWrites","dynamic":true}],
  ["test/staging/sm/strict/15.5.5.2.js",{"sha256":"3e5c9bf87de74aa8ce858352840a7d3b77ba0ec15e07f4911b38529e5175aa73","kind":"index","probes":2,"profile":"smStrictWrites","dynamic":true}],
  ["test/staging/sm/strict/8.12.5.js",{"sha256":"7d7113ddb9197de845929166dd3d0bbeaaf515d668ae826239d914c6f4942351","kind":"write","probes":16,"profile":"smStrictWrites","dynamic":true}],
  ["test/staging/sm/strict/8.12.7.js",{"sha256":"2412dc3bd40dd565d8593e1a3b9925b2d1987abc285472fcb2fed1268547ed34","kind":"delete","probes":4,"profile":"smStrictWrites","dynamic":true}],
]);

const gate = strictGate(cases, "smStrictWrites");
export const { permitsEval, verifyEval } = gate;
export const raisesType = Symbol("raises TypeError");

// Auxiliary realms only. Check each expectation constructor and its actual
// predicate invocation. The direct eval inside the pinned helper is intact.
export function observePredicates(ctx, path, rows, install = () => () => {}) {
  const T = ctx.TypeError, has = ctx.Symbol.hasInstance, errors = new Set();
  const predicates = [];
  let row = 0, expectedError = false, active = false;
  for (const name of ["returns", "raisesException"]) {
    ctx[name] = new Proxy(ctx[name], {
      apply(fn, self, args) {
        assert.equal(active, false, path);
        assert.equal(args.length, 1, path);
        if (name === "raisesException") assert.equal(args[0], T, path);
        const predicate = Reflect.apply(fn, self, args);
        assert.equal(typeof predicate, "function", path);
        predicates.push([predicate, name === "returns" ? args[0] : raisesType]);
        return predicate;
      },
    });
  }
  Object.defineProperty(T, has, { configurable: true, value: new Proxy(T[has], {
    apply(fn, self, args) {
      assert.equal(self, T, path);
      assert.equal(active && expectedError, true, path);
      assert.equal(args.length, 1, path);
      assert.equal(Object.getPrototypeOf(args[0]), T.prototype, path);
      assert.equal(args[0].constructor, T, path);
      assert.ok(!errors.has(args[0]), path);
      errors.add(args[0]);
      const hit = Reflect.apply(fn, self, args);
      assert.equal(hit, true, path);
      expectedError = false;
      return hit;
    },
  }) });
  ctx.testLenientAndStrict = new Proxy(ctx.testLenientAndStrict, {
    apply(fn, self, args) {
      assert.equal(args.length, 3, path);
      const [code, loose, strict] = args;
      const entry = rows[row++];
      assert.equal(code, entry.code, path);
      assert.equal(predicates.length, 2, path);
      assert.equal(predicates[0][0], loose, path);
      assert.equal(predicates[1][0], strict, path);
      assert.notEqual(loose, strict, path);
      assert.equal(predicates[0][1], entry.loose, path);
      assert.equal(predicates[1][1], entry.strict, path);
      predicates.length = 0;
      let index = 0;
      const wrap = (test, tight) => new Proxy(test, {
        apply(f, receiver, argv) {
          assert.equal(index++, tight ? 0 : 1, path);
          assert.equal(argv.length, 1, path);
          assert.equal(argv[0], (tight ? "'use strict'; " : "") + code, path);
          const check = install(entry, tight);
          expectedError = (tight ? entry.strict : entry.loose) === raisesType;
          active = true;
          const ok = Reflect.apply(f, receiver, argv);
          active = false;
          assert.equal(expectedError, false, path);
          assert.equal(ok, true, path);
          check();
          return ok;
        },
      });
      const ok = Reflect.apply(fn, self, [code, wrap(loose, false), wrap(strict, true)]);
      assert.equal(index, 2, path);
      assert.equal(ok, true, path);
      return ok;
    },
  });
  return result => {
    assert.equal(result, undefined, path);
    assert.equal(row, rows.length, path);
    assert.equal(predicates.length, 0, path);
    assert.equal(errors.size, rows.reduce((n, e) =>
      n + Number(e.strict === raisesType) + Number(e.loose === raisesType), 0), path);
  };
}

const fields = ["all", "nowrite", "noconfig", "noble"];
function rowsFor(kind) {
  const rows = [];
  function add(code, loose, strict, factory, action, index) {
    rows.push({ code, loose, strict, factory, action, index });
  }
  if (kind === "index" || kind === "length") {
    const key = kind === "length" ? ".length" : "[0]";
    if (kind === "length") {
      add("var s = str(); s.length = 1; s.length", 3, raisesType, "str");
      add("var s = str(); delete s.length", false, raisesType, "str");
    }
    add('"foo"' + key + " = 1", 1, raisesType);
    add('delete "foo"' + key, false, raisesType);
  } else if (kind === "delete") {
    for (const [i, key] of fields.entries()) {
      add("var o = setup(); delete o." + key, i < 2, i < 2 ? true : raisesType, "setup", kind, i);
    }
  } else {
    assert.equal(kind, "write");
    for (const name of ["obj", "arr"]) {
      const id = name[0];
      const access = i => name === "obj" ? "." + fields[i] : "[" + i + "]";
      for (let i = 0; i < 4; i++) {
        const target = id + access(i);
        add("var " + id + " = " + name + "(); " + target + " = 2; " + target,
          i % 2 ? 1 : 2, i % 2 ? raisesType : 2, name, kind, i);
      }
      const target = name + "()" + access(1);
      for (const sign of ["++", "--"]) {
        add(target + sign, 1, raisesType, name, "update", 1);
        add(sign + target, sign === "++" ? 2 : 0, raisesType, name, "update", 1);
      }
    }
  }
  return rows;
}

function layout(ctx, path, entry, object, after) {
  const { factory, action, index } = entry;
  if (factory === "str") {
    assert.equal(Object.getPrototypeOf(object), ctx.String.prototype, path);
    assert.equal(Reflect.apply(ctx.String.prototype.valueOf, object, []), "foo", path);
    assert.deepEqual(Reflect.ownKeys(object), ["0", "1", "2", "length"], path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(object, "length"),
      { value: 3, writable: false, enumerable: false, configurable: false }, path);
    for (let i = 0; i < 3; i++) assert.deepEqual(Object.getOwnPropertyDescriptor(object, i),
      { value: "foo"[i], writable: false, enumerable: true, configurable: false }, path);
    return;
  }
  const array = factory === "arr";
  assert.equal(Array.isArray(object), array, path);
  assert.equal(Object.getPrototypeOf(object), array ? ctx.Array.prototype : ctx.Object.prototype, path);
  const keys = [];
  for (let i = 0; i < 4; i++) {
    if (after && action === "delete" && i === index && i < 2) continue;
    const key = array ? String(i) : fields[i];
    keys.push(key);
    const written = after && i === index && action === "write" && i % 2 === 0;
    assert.deepEqual(Object.getOwnPropertyDescriptor(object, key), {
      value: written ? 2 : 1, enumerable: true, writable: i % 2 === 0, configurable: i < 2,
    }, path);
  }
  if (array) {
    keys.push("length");
    assert.deepEqual(Object.getOwnPropertyDescriptor(object, "length"),
      { value: 4, writable: true, enumerable: false, configurable: false }, path);
  }
  assert.deepEqual(Reflect.ownKeys(object), keys, path);
}

export const smStrictWrites = gate.observer((ctx, { path }, spec) => {
  const rows = rowsFor(spec.kind);
  assert.equal(rows.length, spec.probes, path);
  const seen = new Set();
  return observePredicates(ctx, path, rows, entry => {
    const name = entry.factory;
    if (!name) return () => {};
    const original = ctx[name];
    let object;
    ctx[name] = new Proxy(original, {
      apply(fn, self, args) {
        assert.equal(args.length, 0, path);
        assert.equal(object, undefined, path);
        object = Reflect.apply(fn, self, args);
        assert.ok(!seen.has(object), path);
        seen.add(object);
        layout(ctx, path, entry, object, false);
        return object;
      },
    });
    return () => {
      ctx[name] = original;
      assert.ok(object, path);
      layout(ctx, path, entry, object, true);
    };
  });
});
