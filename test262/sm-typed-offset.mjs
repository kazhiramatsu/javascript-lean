import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/sort_byteoffset.js",{"sha256":"8ab9ab128050c712775a77cce7e1259469216b9f2c10c68b82dce289089cfcd7","kind":"offset","probes":60,"profile":"smTypedOffset","calls":40,"helpers":20,"hosts":1}],
]);

// Capture both Function.prototype.call implementations without
// substituting either array element or changing the two sort functions.
export const smTypedOffset = makeObserver(cases,(ctx,{path},mode,spec) => {
  const { all,prototype } = shell(ctx,path);
  const slots = ["buffer","byteOffset","length","byteLength"].map(name =>
    Object.getOwnPropertyDescriptor(prototype,name).get);
  const ordinary = Object.getOwnPropertyDescriptor(ctx.ArrayBuffer.prototype,"byteLength").get;
  const shared = Object.getOwnPropertyDescriptor(ctx.SharedArrayBuffer.prototype,"byteLength").get;
  const donated = new Set(), wrapped = new Set(), used = new Set();
  const helper = [];
  const local = ctx.Int32Array.prototype.sort;
  let peer, peerSort, inside, calls = 0, helpers = 0, waiting = false;
  const pushes = ctx.Array.prototype.push;
  function bounds(view,ctor,n,off) {
    assert.equal(Object.getPrototypeOf(view),ctor.prototype,path);
    const [block,start,count,bytes] = slots.map(read => Reflect.apply(read,view,[]));
    assert.equal(start,off,path);
    assert.equal(count,n,path);
    assert.equal(bytes,n * ctor.BYTES_PER_ELEMENT,path);
    return block;
  }
  function inspect() {
    const index = Math.floor(calls/2), ctor = all[index], width = ctor.BYTES_PER_ELEMENT;
    assert.equal(ctx.ctor,ctor,path);
    assert.equal(ctx.otherGlobal,peer,path);
    assert.equal(ctx.sortFunctions.length,2,path);
    assert.equal(ctx.sortFunctions[0],local,path);
    assert.equal(ctx.sortFunctions[1],peerSort,path);
    assert.equal(Reflect.apply(ordinary,ctx.ab,[]),1025 * width,path);
    const a = bounds(ctx.ta,ctor,1024,width);
    const b = bounds(ctx.testArray,ctor,1,0);
    if (index >= 10) {
      assert.equal(helper.length,2,path);
      assert.equal(a,helper[0],path);
      assert.equal(b,helper[1],path);
      assert.notEqual(a,b,path);
      assert.notEqual(a,ctx.ab,path);
      assert.notEqual(b,ctx.ab,path);
      for (const buf of helper) assert.equal(Reflect.apply(shared,buf,[]),1025 * width,path);
      const input = new ctx.Uint8Array(ctx.ab);
      for (let i=0;i<input.length;i++) if (input[i] !== 0) assert.fail(path);
    } else {
      assert.equal(helper.length,0,path);
      assert.equal(a,ctx.ab,path);
      assert.equal(b,ctx.ab,path);
    }
    assert.notEqual(ctx.ta,ctx.testArray,path);
    assert.equal(ctx.testArray[0],1,path);
    for (let i=0;i<1024;i++) if (!Object.is(ctx.ta[i],0)) assert.fail(path);
  }
  function instrument(realm,fn,position) {
    const f = realm.Function.prototype;
    const original = f.call;
    f.call = new Proxy(original,{
      apply(entry,self,args) {
        if (self !== fn) return Reflect.apply(entry,self,args);
        assert.equal(waiting,false,path);
        assert.equal(position,calls%2,path);
        assert.equal(ctx.sortFn,self,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],ctx.ta,path);
        if (position === 0) {
          assert.equal(donated.has(ctx.ab),false,path);
          assert.equal(used.has(ctx.ta),false,path);
          assert.equal(used.has(ctx.testArray),false,path);
          donated.add(ctx.ab);
          used.add(ctx.ta);
          used.add(ctx.testArray);
          inside = { a:ctx.ta,b:ctx.testArray,ab:ctx.ab };
        }
        assert.equal(inside.a,ctx.ta,path);
        assert.equal(inside.b,ctx.testArray,path);
        assert.equal(inside.ab,ctx.ab,path);
        inspect();
        const result = Reflect.apply(entry,self,args);
        assert.equal(result,ctx.ta,path);
        inspect();
        waiting = true;
        return result;
      },
    });
  }
  ctx.Array.prototype.push = new Proxy(pushes,{
    apply(fn,self,args) {
      if (self !== ctx.sortFunctions) return Reflect.apply(fn,self,args);
      assert.equal(peer,undefined,path);
      peer = ctx.otherGlobal;
      assert.notEqual(peer.Int32Array,ctx.Int32Array,path);
      peerSort = peer.Int32Array.prototype.sort;
      assert.notEqual(peerSort,local,path);
      assert.equal(self.length,1,path);
      assert.equal(self[0],local,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],peerSort,path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,2,path);
      ctx.Array.prototype.push = pushes;
      instrument(ctx,local,0);
      instrument(peer,peerSort,1);
      return out;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      if (waiting) {
        inspect();
        assert.equal(args[0],ctx.testArray[0],path);
        assert.equal(args[1],1,path);
        waiting = false;
        if (++calls % 2 === 0) helper.length = 0;
      } else {
        assert.ok(calls >= 20 && calls < spec.calls && calls%2 === 0,path);
        assert.equal(ctx.ctor,all[calls/2],path);
        const [block,expected] = args;
        assert.equal(block,expected,path);
        assert.equal(Object.getPrototypeOf(block),ctx.SharedArrayBuffer.prototype,path);
        assert.ok(helper.length < 2,path);
        assert.equal(wrapped.has(block),false,path);
        wrapped.add(block);
        helper.push(block);
        helpers++;
      }
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      return out;
    },
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(waiting,false,path);
    assert.equal(donated.size,20,path);
    assert.equal(used.size,40,path);
    assert.equal(wrapped.size,spec.helpers,path);
    assert.equal(helper.length,0,path);
    assert.equal(calls,spec.calls,path);
    assert.equal(helpers,spec.helpers,path);
    assert.equal(helpers+calls,spec.probes,path);
  };
});
