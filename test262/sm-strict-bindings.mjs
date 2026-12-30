import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/strict/8.7.2-01.js",{"sha256":"6bb563c870534a53518d8c0372a43faecd63e8394396ddad691c1848cedcba62","kind":"mutable","probes":0,"profile":"smStrictBindings"}],
  ["test/staging/sm/strict/regress-532041.js",{"sha256":"9e0f6e7ea1ce6848981c4ee46e5ca97c5508db7af64de052c08386fa1bf089f9","kind":"parameters","probes":0,"profile":"smStrictBindings"}],
  ["test/staging/sm/strict/assign-to-callee-name.js",{"sha256":"1908e59b56b57be6fb33414668b02d7310068bc3d50e11512600347f9004ee1c","kind":"callee","probes":2,"profile":"smStrictBindingsSloppy"}],
]);


function metadata(ctx, name, arity, path) {
  assert.equal(typeof ctx.f, "function", path);
  assert.equal(ctx.f.name, name, path);
  assert.equal(ctx.f.length, arity, path);
  assert.equal(ctx.f.prototype.constructor, ctx.f, path);
  assert.equal(Object.getPrototypeOf(ctx.f), ctx.Function.prototype, path);
}

function callee(ctx, path, controls, auxiliary) {
  let step = 0;
  const original = controls.throws;
  controls.throws = function (type, fn) {
    assert.equal(arguments.length, 2, path);
    assert.equal(step++, 0, path);
    assert.equal(type, ctx.TypeError, path);
    assert.equal(fn, ctx.f, path);
    metadata(ctx, "assignSelfStrict", 0, path);
    assert.equal("assignSelfStrict" in ctx, false, path);
    assert.ok(Object.hasOwn(ctx, "assignSelf"), path);
    assert.equal(ctx.assignSelf, undefined, path);
    if (!auxiliary) return Reflect.apply(original, this, [type, fn]);
    let error;
    try { Reflect.apply(fn, undefined, []); } catch (e) { error = e; }
    assert.equal(Object.getPrototypeOf(error), ctx.TypeError.prototype, path);
    assert.equal(error.constructor, type, path);
    assert.equal("assignSelfStrict" in ctx, false, path);
    assert.equal(ctx.assignSelf, undefined, path);
  };
  controls.sameValue = new Proxy(controls.sameValue, {
    apply(fn, self, args) {
      assert.equal(args.length, 2, path);
      assert.equal(step++, 1, path);
      assert.equal(ctx.assignSelf, 42, path);
      assert.equal(args[0], ctx.assignSelf, path);
      assert.equal(args[1], 42, path);
      return Reflect.apply(fn, self, args);
    },
  });
  return result => {
    assert.equal(result, undefined, path);
    assert.equal(step, 2, path);
    assert.equal("assignSelfStrict" in ctx, false, path);
    assert.equal(ctx.assignSelf, 42, path);
    assert.equal(ctx.f2.name, "assignSelf", path);
    assert.equal(ctx.f2.length, 0, path);
    assert.notEqual(ctx.f2, ctx.f, path);
  };
}

function install(ctx, row, mode, spec, source) {
  const { path } = row;
  if (spec.kind === "mutable") {
    return result => {
      assert.equal(result, 1, path);
      assert.equal("let_declared" in ctx, false, path);
      assert.equal(new Script("let_declared").runInContext(ctx, { timeout: 1000 }), 1, path);
    };
  }
  if (spec.kind === "parameters") {
    return result => {
      assert.equal(result, mode === "strict" ? "use strict" : undefined, path);
      metadata(ctx, "f", 5, path);
      const descriptor = Object.getOwnPropertyDescriptor(ctx.f, "length");
      assert.equal(descriptor.writable, false, path);
      assert.equal(descriptor.enumerable, false, path);
      assert.equal(descriptor.configurable, true, path);
      for (let i = 1; i <= 7; i++) {
        assert.equal("a" + i in ctx, false, path);
        assert.equal("v" + i in ctx, false, path);
      }
    };
  }
  assert.equal(spec.kind, "callee", path);
  assert.equal(mode, "sloppy", path);
  const done = callee(ctx, path, ctx.assert, false);
  return result => {
    done(result);
    instrument(row, mode, spec, source, aux => {
      const controls = new Script("assert").runInContext(aux, { timeout: 1000 });
      return callee(aux, path, controls, true);
    });
  };
}

const select = profile => new Map([...cases].filter(([, spec]) => spec.profile === profile));
export const smStrictBindings = makeObserver(select("smStrictBindings"), install);
export const smStrictBindingsSloppy = makeObserver(select("smStrictBindingsSloppy"), install);
