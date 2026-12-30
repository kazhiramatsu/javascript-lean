import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/superCallOrder.js",{"sha256":"8988c3fb8a30d15fe593dc2889d5c1e6271e279d74838f11add6e43f436334db","kind":"order","probes":1,"profile":"smSuperOrder","mutations":2}],
]);

function monitor(ctx, { path }, mode, spec) {
  const get = Object.getPrototypeOf;
  const lookup = [new Script("beforeSwizzle"), new Script("beforeThrow")];
  const constructors = [];
  const expected = [];
  const set = ctx.Object.setPrototypeOf, sin = ctx.Math.sin;
  let checked = 0;
  const end = observeClassThrows(ctx, path, expected, fn => {
    assert.equal(constructors.length, 2, path);
    assert.equal(get(constructors[0]), null, path);
    assert.equal(get(constructors[1]), sin, path);
    assert.equal(get(fn), ctx.Function.prototype, path);
    assert.equal(Object.hasOwn(fn, "prototype"), false, path);
    assert.equal(++checked, 1, path);
  });
  const wrapped = new Proxy(set, {
    apply(fn, receiver, args) {
      const i = constructors.length;
      assert.ok(i < lookup.length, path);
      const target = lookup[i].runInContext(ctx, { timeout: 1000 });
      const next = i === 0 ? null : sin;
      assert.equal(receiver, ctx.Object, path);
      assert.equal(args.length, 2, path);
      assert.equal(args[0], target, path);
      assert.equal(args[1], next, path);
      assert.equal(get(target), ctx.base, path);
      assert.equal(get(target.prototype), ctx.base.prototype, path);
      assert.equal(typeof ctx.MyError, "function", path);
      if (i === 0) {
        assert.notEqual(ctx.MyError, ctx.TypeError, path);
        assert.equal(get(ctx.MyError.prototype), ctx.Object.prototype, path);
        expected.push(ctx.MyError);
      } else assert.equal(ctx.MyError, expected[0], path);
      const proto = target.prototype;
      const out = Reflect.apply(fn, receiver, args);
      assert.equal(out, target, path);
      assert.equal(get(target), next, path);
      assert.equal(target.prototype, proto, path);
      assert.equal(get(proto), ctx.base.prototype, path);
      constructors.push(target);
      return out;
    }
  });
  ctx.Object.setPrototypeOf = wrapped;
  return result => {
    try {
      end();
      assert.equal(ctx.Object.setPrototypeOf, wrapped, path);
      assert.equal(result, undefined, path);
      assert.equal(checked, spec.probes, path);
      assert.equal(constructors.length, spec.mutations, path);
      assert.notEqual(constructors[0], constructors[1], path);
      assert.equal(get(constructors[0]), null, path);
      assert.equal(get(constructors[1]), sin, path);
      for (const prop of ["thrower", "beforeSwizzle", "beforeThrow"])
        assert.equal(Object.hasOwn(ctx, prop), false, path);
    } finally {
      ctx.Object.setPrototypeOf = set;
    }
  };
}

export const smSuperOrder = makeObserver(cases, monitor);

// The pinned runtime observes the constructor's new null prototype. The
// original stops before the second class is initialized. Check that fact
// in the unmodified execution and again with the mutation instrumented.
export const superOrderPath = smSuperOrder.paths[0];
export const superOrderMessage = "Super constructor null of beforeSwizzle is not a constructor";

export function validateSuperOrder(row,profile) {
  const {path} = row;
  assert.equal(path,superOrderPath);
  const record = cases.get(path);
  assert.equal(profile,record.profile,path);
  assert.equal(row.sha256,record.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function observeSuperOrder(row,source,harness,mode) {
  const {path} = row;
  validateSuperOrder(row,"smSuperOrder");
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const init = () => {
    const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const name of row.harness)
      new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
    return ctx;
  };
  const strict = mode === "strict";
  const prefix = strict ? '"use strict";\n' : "";
  const original = new Script(prefix + source,{filename:path});
  const options = {timeout:1000};
  const first = new Script("beforeSwizzle");
  const second = new Script("beforeThrow");
  for (const hooked of [false,true]) {
    const ctx = init();
    let changed = 0;
    if (hooked) {
      ctx.Object.setPrototypeOf = new Proxy(ctx.Object.setPrototypeOf,{apply(fn,self,args) {
        assert.equal(changed++,0,path);
        const target = first.runInContext(ctx,options);
        assert.equal(self,ctx.Object,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],target,path);
        assert.equal(args[1],null,path);
        assert.equal(Object.getPrototypeOf(target),ctx.base,path);
        const out = Reflect.apply(fn,self,args);
        assert.equal(out,target,path);
        assert.equal(Object.getPrototypeOf(target),null,path);
        return out;
      }});
      ctx.assert.throws = () => assert.fail("unreachable second test in " + path);
    }
    assert.throws(() => original.runInContext(ctx,options),err =>
      err instanceof ctx.TypeError && err.constructor === ctx.TypeError &&
      err.message === superOrderMessage &&
      err.stack.includes("at new beforeSwizzle (" + path + ":" + (strict ? 14 : 13) + ":9)"),path);
    assert.equal(changed,hooked ? 1 : 0,path);
    const ctor = first.runInContext(ctx,options);
    assert.equal(Object.getPrototypeOf(ctor),null,path);
    assert.equal(Object.getPrototypeOf(ctor.prototype),ctx.base.prototype,path);
    assert.throws(() => second.runInContext(ctx,options),err =>
      err instanceof ctx.ReferenceError && err.constructor === ctx.ReferenceError,path);
  }

  // Diagnostic only. Move that write past super so the second half runs.
  // Its throwing argument must still take precedence over the failed
  // constructor check on Math.sin. Only the original goes to Lean.
  const control = source.replace("super(Object.setPrototypeOf(beforeSwizzle, null));",
    "super(); Object.setPrototypeOf(beforeSwizzle, null);");
  assert.notEqual(control,source,path);
  const ctx = init();
  const done = monitor(ctx,row,mode,cases.get(path));
  done(new Script(prefix + control,{filename:"control/"+path}).runInContext(ctx,options));
  return 1;
}
