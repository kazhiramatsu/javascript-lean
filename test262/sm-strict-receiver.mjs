import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/strict/10.4.3.js",{"sha256":"79715644338bd67f44b70a9c05c4b3d7fde287a8560c947b8426bc37680db869","kind":"call","probes":24,"profile":"smStrictReceiverSloppy"}],
  ["test/staging/sm/strict/15.3.4.5.js",{"sha256":"f215c6b1937f812bd28b08b21bf289aaa167dca8fce14620bc995d72a400bba3","kind":"bound","probes":12,"profile":"smStrictReceiverSloppy"}],
  ["test/staging/sm/strict/this-for-function-expression-recursion.js",{"sha256":"31734d37492d4165851fd0a7bb70780bd9b653dd43f9adc7aa1c5e403eb4d102","kind":"recur","probes":2,"profile":"smStrictReceiverSloppy"}],
  ["test/staging/sm/strict/strict-this-is-not-truthy.js",{"sha256":"8b67f6d266f086318537c09f0624803f8f90904b1b51e213b953a7baf1867334","kind":"not","probes":1,"profile":"smStrictReceiver"}],
]);


const obj = Symbol("object literal");

function install(ctx, { path }, mode, spec) {
  const root = ctx.globalThis;
  const expected = {
    call: ["", true, 42, null, undefined, obj, true, true, true, 42, 42, "", "",
      true, true, true, root, root, obj, true, true, true, true, true],
    bound: [true, 42, "", null, undefined, obj, true, true, true, root, root, obj],
    recur: [root, undefined],
    not: [true],
  }[spec.kind];
  if (spec.kind !== "not") assert.equal(mode, "sloppy", path);
  assert.equal(expected.length, spec.probes, path);
  const prototypes = [ctx.Boolean.prototype, ctx.Number.prototype, ctx.String.prototype];
  let count = 0, saved;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
    apply(fn, self, args) {
      assert.equal(args.length, 2, path);
      assert.ok(count < expected.length, path);
      let value = expected[count++];
      if (value === obj) {
        value = ctx.obj;
        assert.equal(Object.getPrototypeOf(value), ctx.Object.prototype, path);
        assert.notEqual(value, root, path);
        if (saved !== undefined) assert.equal(value, saved, path);
        saved = value;
      }
      assert.equal(args[0], value, path);
      assert.equal(args[1], value, path);
      return Reflect.apply(fn, self, args);
    },
  });
  return result => {
    assert.equal(result, undefined, path);
    assert.equal(count, expected.length, path);
    if (spec.kind === "call") {
      for (const name of ["strict", "lenient"]) {
        assert.equal(ctx[name + "String"], name, path);
        assert.equal(typeof ctx[name], "function", path);
        for (const p of prototypes) {
          assert.deepEqual(Object.getOwnPropertyDescriptor(p, name), {
            value: ctx[name], enumerable: true, writable: true, configurable: true,
          }, path);
        }
      }
    }
  };
}

const select = profile => new Map([...cases].filter(([, spec]) => spec.profile === profile));
export const smStrictReceiver = makeObserver(select("smStrictReceiver"), install);
export const smStrictReceiverSloppy = makeObserver(select("smStrictReceiverSloppy"), install);
