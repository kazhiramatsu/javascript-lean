import assert from "node:assert/strict";
import { constants, createContext, Script } from "node:vm";

// A contextified sandbox can route a global var read through an inherited
// accessor even after the Script has created an own data property.
// Synchronous Scripts need ordinary global declaration and lookup semantics.
export function scriptContext(options) {
  assert.ok(constants.DONT_CONTEXTIFY, "ordinary vm globals are required");
  return createContext(constants.DONT_CONTEXTIFY, options);
}

// The profile fixes the number of fresh intrinsic environments. None
// of the new globals inherits the harness or another host hook.
function factory(ctx, count, register) {
  const arrays = new Set([new Script("Array").runInContext(ctx, { timeout: 1000 })]);
  const constructors = new Set([new Script("TypeError").runInContext(ctx, { timeout: 1000 })]);
  const host = Object.freeze({
    createRealm() {
      assert.ok(constructors.size <= count, "unexpected extra realm");
      const global = new Script("globalThis").runInContext(scriptContext(), { timeout: 1000 });
      assert.ok(!constructors.has(global.TypeError), "reused TypeError constructor");
      assert.ok(!arrays.has(global.Array), "reused Array constructor");
      register?.(global);
      arrays.add(global.Array);
      constructors.add(global.TypeError);
      return Object.freeze({ global });
    },
  });
  return { host, check: () => assert.equal(constructors.size, count + 1, "missing factory realm") };
}

export function factoryHost(ctx, count, register) {
  const { host, check } = factory(ctx, count, register);
  Object.defineProperty(ctx, "$262", { value: host });
  return check;
}

// Only the detachArrayBuffer.js profile gets this hook. Each accepted
// script detaches at least one fresh fixed-length buffer. The copy is
// zero bytes long and never escapes. Capture both intrinsics in the
// observable realm before running the harness or test.
export function detachHost(ctx) {
  const count = new Script(`((transfer, apply) => {
    let completed = 0;
    const host = Object.freeze({
      detachArrayBuffer(buffer) {
        apply(transfer, buffer, [0]);
        completed++;
      }
    });
    Object.defineProperty(globalThis, "$262", { value: host });
    return () => completed;
  })(ArrayBuffer.prototype.transfer, Reflect.apply)`).runInContext(ctx, { timeout: 1000 });
  return expected => expected === undefined
    ? assert.ok(count() > 0, "missing ArrayBuffer detachment")
    : assert.equal(count(), expected, "unexpected detachment count");
}

// Each callback must detach one fresh buffer owned by the selected
// realm. Only the cross-realm profile exposes createRealm. The selected helper, including its constructor list and
// order, is observed at run time. The path does not select the family.
export function foreignArrayHost(ctx) { return arrayVisitHost(ctx, true); }
export function localArrayHost(ctx) { return arrayVisitHost(ctx, false); }

function arrayVisitHost(ctx, crossRealm) {
  let foreign, active, expected;
  let prototype = ctx.ArrayBuffer.prototype;
  const calls = [], buffers = new Set();
  const other = crossRealm && factory(ctx, 1, global => {
    foreign = global;
    prototype = global.ArrayBuffer.prototype;
    assert.notEqual(prototype, ctx.ArrayBuffer.prototype);
    assert.equal("$262" in global, false);
  });
  const transfer = new Script(`((apply, move, detached) =>
    buffer => {
      if (apply(detached, buffer, [])) throw new TypeError("already detached");
      apply(move, buffer, [0]);
      return apply(detached, buffer, []);
    })(Reflect.apply, ArrayBuffer.prototype.transfer,
      Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "detached").get)`)
    .runInContext(ctx, { timeout: 1000 });
  const install = new Script(`(create, detach) => Object.defineProperty(globalThis, "$262", {
    value: Object.freeze({
      ...(create ? { createRealm() { return create(); } } : {}),
      detachArrayBuffer(buffer) { detach(buffer); }
    })
  })`).runInContext(ctx, { timeout: 1000 });
  install(crossRealm && other.host.createRealm, buffer => {
    assert.ok(active, "detachment outside constructor visit");
    assert.equal(Object.getPrototypeOf(buffer), prototype,
      crossRealm ? "expected foreign ArrayBuffer" : "expected local ArrayBuffer");
    assert.ok(!buffers.has(buffer), "repeated ArrayBuffer");
    assert.equal(transfer(buffer), true, "transfer must detach");
    buffers.add(buffer);
    active.count++;
  });
  function observe() {
    const groups = [
      ["testWithTypedArrayConstructors", Array.from(ctx.typedArrayConstructors)],
      ["testWithBigIntTypedArrayConstructors", [ctx.BigInt64Array, ctx.BigUint64Array]],
    ];
    assert.equal(groups[0][1].length, ctx.Float16Array === undefined ? 9 : 10);
    for (const [key, group] of groups) {
      ctx[key] = new Proxy(ctx[key], {
        apply(fn, receiver, [callback, ...args]) {
          assert.equal(expected, undefined, "duplicate constructor traversal");
          expected = group;
          const visit = new Proxy(callback, {
            apply(body, self, values) {
              const [ctor] = values;
              assert.equal(ctor, expected[calls.length], "unexpected constructor");
              if (crossRealm) {
                assert.ok(foreign, "create the foreign realm before traversal");
                assert.equal(typeof foreign[ctor.name], "function");
                assert.notEqual(foreign[ctor.name], ctor);
                assert.notEqual(foreign[ctor.name].prototype, ctor.prototype);
              }
              active = { count: 0 };
              try {
                const result = Reflect.apply(body, self, values);
                assert.equal(active.count, 1, "one transfer per constructor");
                calls.push(ctor);
                return result;
              } finally { active = undefined; }
            },
          });
          return Reflect.apply(fn, receiver, [visit, ...args]);
        },
      });
    }
  }
  return { observe, check() {
    if (crossRealm) other.check();
    assert.ok(expected, "missing constructor traversal");
    assert.deepEqual(calls, expected, "incomplete constructor traversal");
    assert.equal(buffers.size, expected.length);
    return buffers.size;
  } };
}

// The descriptor profile models only selected intrinsic fields on
// fresh arrays, boxed primitives, regular expressions, dates and errors.
// Reserve their other string names before treating a field as new.
export function intrinsicInventory() {
  const names = new Script(`(() => {
    const seen = new Set();
    for (const value of [Object.prototype, Array.prototype, new Error(), Error.prototype,
      Boolean.prototype, String.prototype, Number.prototype, Date.prototype, /a/, RegExp.prototype]) {
      for (const key of Object.getOwnPropertyNames(value)) seen.add(key);
    }
    return [...seen];
  })()`).runInNewContext({}, { timeout: 1000 });
  return [...names].sort();
}

export function compareIntrinsicNames(modeled) {
  const actual = intrinsicInventory();
  assert.deepEqual(modeled.toSorted(), actual, "unexpected change in intrinsic properties");
  return actual.length;
}

// Parser profiles in this inventory use ASCII identifiers without '$'.
export const isRealmName = name => typeof name === "string" && /^[A-Za-z_]\w*$/.test(name);

// Check local identifiers, error constructors and all intrinsic names.
// Non-enumerable and inherited names count as bindings.
// Check the union of the exact harness combinations used by the profiles.
const bindings = new Script(`(() => {
  const names = [];
  for (let x = this; x !== null; x = Object.getPrototypeOf(x)) {
    names.push(...Object.getOwnPropertyNames(x));
  }
  return names;
})()`);

export function realmInventory(harness) {
  const names = new Set();
  for (const extra of [[], ["compareArray.js"], ["propertyHelper.js"], ["doneprintHandle.js"],
    ["compareArray.js", "propertyHelper.js"], ["doneprintHandle.js", "promiseHelper.js"],
    ["doneprintHandle.js", "asyncHelpers.js"], ["deepEqual.js"],
    ["doneprintHandle.js", "deepEqual.js", "asyncHelpers.js"],
    ["doneprintHandle.js", "asyncHelpers.js", "deepEqual.js"],
    ["doneprintHandle.js", "compareArray.js"], ["doneprintHandle.js", "propertyHelper.js"]]) {
    const async = extra.includes("doneprintHandle.js");
    const ctx = async ? createContext({ report() {}, assertionFailure() {}, print() {} }) : scriptContext();
    for (const name of ["assert.js", "sta.js", ...extra]) {
      const script = new Script(harness.get(name), { filename: "harness/" + name });
      script.runInContext(ctx, { timeout: 1000 });
    }
    for (const name of bindings.runInContext(ctx, { timeout: 1000 })) {
      if (isRealmName(name)) names.add(name);
    }
  }
  return [...names].sort();
}

export function compareRealmNames(harness, modeled) {
  const actual = realmInventory(harness);
  assert.deepEqual(modeled.toSorted(), actual, "unexpected change in Script globals");
  return actual.length;
}
