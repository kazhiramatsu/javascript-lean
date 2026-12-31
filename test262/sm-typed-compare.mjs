import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/sort-non-function.js",{"sha256":"532e3feeda2a43d902d20efaa58a458b71c18338d69f0290aaaec65d72ecbada","kind":"empty","probes":6,"profile":"smTypedCompare","sortCalls":12}],
]);

export const smTypedCompare = makeObserver(cases,(ctx,{path},mode,{probes,sortCalls}) => {
  const checked = observeClassThrows(ctx,path,Array(probes).fill(ctx.TypeError));
  const proto = Object.getPrototypeOf(ctx.Int32Array.prototype);
  const method = proto.sort;
  const ctor = ctx.Int32Array;
  const candidates = new Set();
  let receiver, buffer, calls = 0;
  function empty(a) {
    assert.equal(a,receiver,path);
    assert.equal(Object.getPrototypeOf(a),ctor.prototype,path);
    assert.equal(a.length,0,path);
    assert.equal(a.buffer,buffer,path);
    assert.equal(a.buffer.detached,false,path);
    assert.deepEqual(Reflect.ownKeys(a),[],path);
  }
  proto.sort = new Proxy(method,{apply(fn,self,args) {
    const i = calls++, x = args[0];
    if (i === 0) {
      receiver = self;
      buffer = self.buffer;
    }
    empty(self);
    assert.equal(args.length,i === 11 ? 0 : 1,path);
    switch (i) {
      case 0: assert.equal(x,null,path); break;
      case 1: assert.equal(x,0,path); break;
      case 2: assert.equal(x,true,path); break;
      case 3: assert.equal(typeof x,"symbol",path); break;
      case 4: assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path); break;
      case 5: assert.equal(Object.getPrototypeOf(x),ctx.Array.prototype,path); break;
      case 6: case 11: assert.equal(x,undefined,path); break;
      case 7: case 8: case 9: case 10:
        assert.equal(typeof x,"function",path);
        assert.equal(Object.getPrototypeOf(x),ctx.Function.prototype,path);
        assert.equal(types.isProxy(x),i === 10,path);
        assert.equal(Object.hasOwn(x,"prototype"),i >= 9,path);
        if (i === 8) assert.equal(x,ctx.Math.max,path);
        if (i === 9) assert.match(Function.prototype.toString.call(x),/^class\b/,path);
        candidates.add(x);
        break;
      default: assert.fail(path);
    }
    if (i < probes) {
      let error;
      try { Reflect.apply(fn,self,args); } catch (e) { error = e; }
      assert.ok(error instanceof ctx.TypeError,path);
      empty(self);
      throw error;
    }
    const out = Reflect.apply(fn,self,args);
    assert.equal(out,self,path);
    empty(self);
    return out;
  }});
  return output => {
    checked();
    assert.equal(calls,sortCalls,path);
    assert.equal(candidates.size,4,path);
    assert.equal(new Script("typedArray").runInContext(ctx,{timeout:1000}),receiver,path);
    empty(output);
  };
});
