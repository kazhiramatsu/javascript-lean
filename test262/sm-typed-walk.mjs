import assert from "node:assert/strict";
import { types } from "node:util";
import { makeObserver } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/entries.js",{"sha256":"62796cace695b760377787496627402703fd434808fd15978129e854cd297643","kind":"entries","probes":510,"profile":"smTypedWalk","hosts":1}],
  ["test/staging/sm/TypedArray/keys.js",{"sha256":"4fa956ed61dae0d45fef590b42124bacfd683f2a8d10ae251dde3004ecd34f56","kind":"keys","probes":510,"profile":"smTypedWalk","hosts":1}],
  ["test/staging/sm/TypedArray/values.js",{"sha256":"38831212a376a123370efba188fbc60a8909f7cfe2dd8dc61a0fd0ecdd19b93f","kind":"values","probes":530,"profile":"smTypedWalk","hosts":1}],
]);

// Keep the raw calls in their original realm. Record only the tracked
// typed iterators, leaving the assertion helper's array iterators alone.
export const smTypedWalk = makeObserver(cases,(ctx,{path},mode,spec) => {
  const { all, prototype } = shell(ctx,path);
  const tag = spec.kind;
  const alias = tag === "values";
  const rows = [[],[0],[0,0],[15],[1,2,3],alias ? [42,36] : [0,0],alias ? [42,36] : [0,0]];
  const index = Object.getOwnPropertyDescriptor(prototype,"length").get;
  const bufferOf = Object.getOwnPropertyDescriptor(prototype,"buffer").get;
  const expectedText = alias ? "42,36" : tag==="keys" ? "0,1" : "0,0,1,0";
  const views = new Set(), answers = new Set(), errors = new Set(), buffers = new Set();
  const pending = new Map();
  const metaCount = alias ? 3 : 2;
  let peer, block = 0, metadata = 0, completed = 0, failed = 0, compared = 0;
  let cursor, prepared, sealed, target, awaiting, captured, assertions = 0;
  const here = () => {
    assert.ok(block < all.length,path);
    assert.equal(ctx.constructor,all[block],path);
    return all[block];
  };
  function view(v,foreign,xs) {
    const c = here();
    const type = foreign ? peer[c.name] : c;
    assert.equal(Object.getPrototypeOf(v),type.prototype,path);
    assert.equal(Reflect.apply(index,v,[]),xs.length,path);
    const b = Reflect.apply(bufferOf,v,[]);
    const storage = foreign ? peer.ArrayBuffer : block>=10 ? ctx.SharedArrayBuffer : ctx.ArrayBuffer;
    assert.equal(Object.getPrototypeOf(b),storage.prototype,path);
    assert.equal(b.byteLength,type.BYTES_PER_ELEMENT * xs.length,path);
    assert.ok(!views.has(v) && !buffers.has(b),path);
    if (!foreign && block>=10) assert.equal(b,prepared,path);
    else assert.equal(prepared,undefined,path);
    prepared = undefined;
    views.add(v);
    buffers.add(b);
    for (let i=0;i<xs.length;i++) assert.equal(v[i],xs[i],path);
  }
  function pair(v,realm,i,x) {
    if (tag==="entries") {
      assert.equal(Array.isArray(v),true,path);
      assert.equal(Object.getPrototypeOf(v),realm.Array.prototype,path);
      assert.deepEqual(Reflect.ownKeys(v),["0","1","length"],path);
      assert.equal(v[0],i,path);
      assert.equal(v[1],x,path);
    } else assert.equal(v,tag==="keys" ? i : x,path);
  }
  function answer(result,realm,i,xs) {
    assert.equal(Object.getPrototypeOf(result),realm.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(result),["value","done"],path);
    assert.equal(result.done,i===xs.length,path);
    if (result.done) assert.equal(result.value,undefined,path);
    else pair(result.value,realm,i,xs[i]);
  }
  function tap(realm) {
    const owner = Object.getPrototypeOf(realm.Int8Array.prototype);
    const iterator = Object.getPrototypeOf(new realm.Array()[Symbol.iterator]());
    const method = owner[tag];
    assert.equal(method.name,tag,path);
    assert.equal(method.length,0,path);
    if (alias) assert.equal(owner[Symbol.iterator],method,path);
    owner[tag] = new Proxy(method,{apply(fn,self,args) {
      here();
      assert.equal(args.length,0,path);
      assert.equal(metadata,metaCount,path);
      if (awaiting) {
        assert.equal(self,awaiting.receiver,path);
        assert.equal(realm,ctx,path);
        assert.equal(captured,undefined,path);
        try {
          return Reflect.apply(fn,self,args);
        } catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          assert.ok(!errors.has(error),path);
          errors.add(error);
          captured = error;
          throw error;
        }
      }
      const j = completed;
      assert.ok(j<rows.length,path);
      assert.equal(realm===peer,j===5,path);
      if (j===4) assert.equal(ctx.arr,self,path);
      if (j===6) assert.equal(ctx.arr,self,path);
      assert.equal(compared,j>=5 ? j+3 : j,path);
      view(self,j===6,rows[j]);
      const out = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(out),iterator,path);
      assert.ok(!pending.has(out),path);
      cursor = {id:j,realm,object:out,xs:rows[j],results:[]};
      pending.set(out,cursor);
      return out;
    }});
    if (alias) owner[Symbol.iterator] = owner[tag];
    iterator.next = new Proxy(iterator.next,{apply(fn,self,args) {
      const it = pending.get(self);
      if (!it) return Reflect.apply(fn,self,args);
      assert.equal(it,cursor,path);
      assert.equal(it.realm,realm,path);
      assert.equal(it.id,completed,path);
      assert.equal(args.length,0,path);
      const i = it.results.length;
      assert.ok(i<=it.xs.length,path);
      const out = Reflect.apply(fn,self,args);
      answer(out,realm,i,it.xs);
      assert.ok(!answers.has(out),path);
      it.results.push(out);
      answers.add(out);
      if (out.done) completed++;
      return out;
    }});
  }
  tap(ctx);
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    here();
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    if (!peer) {
      peer = ctx.otherGlobal;
      assert.notEqual(peer.Array,ctx.Array,path);
      assert.notEqual(peer.TypeError,ctx.TypeError,path);
      tap(peer);
    }
    if (metadata<metaCount) {
      const expected = [0,tag,prototype[tag]];
      assert.equal(args[0],expected[metadata++],path);
    } else if (args[0]===expectedText) {
      assert.equal(completed,7,path);
      assert.equal(compared,9,path);
      assert.equal(sealed,undefined,path);
      sealed = true;
    } else {
      assert.ok(block>=10,path);
      assert.equal(prepared,undefined,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.SharedArrayBuffer.prototype,path);
      prepared = args[0];
    }
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    assertions++;
    return result;
  }});
  ctx.assert.deepEqual = new Proxy(ctx.assert.deepEqual,{apply(fn,self,args) {
    here();
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.ok(compared<9,path);
    const [actual,expected] = args;
    const j = compared<4 ? compared : compared===8 ? 5 : 4;
    assert.equal(cursor.id,j,path);
    const row = rows[j];
    if (j===4) {
      const i = compared-4;
      assert.equal(ctx.iterator,cursor.object,path);
      assert.equal(cursor.results.length,i+1,path);
      assert.equal(actual,cursor.results[i],path);
      answer(expected,ctx,i,row);
    } else {
      assert.equal(cursor.results.length,row.length+1,path);
      for (const vector of [actual,expected]) {
        assert.equal(Object.getPrototypeOf(vector),ctx.Array.prototype,path);
        assert.equal(vector.length,row.length,path);
      }
      for (let i=0;i<row.length;i++) {
        assert.equal(actual[i],cursor.results[i].value,path);
        pair(expected[i],cursor.realm,i,row[i]);
      }
    }
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    assertions++;
    compared++;
    return result;
  }});
  ctx.Proxy = new Proxy(ctx.Proxy,{construct(fn,args,ctor) {
    assert.equal(sealed,true,path);
    assert.equal(args.length,2,path);
    assert.equal(target,undefined,path);
    view(args[0],false,[]);
    assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(args[1]),[],path);
    target = Reflect.construct(fn,args,ctor);
    assert.ok(types.isProxy(target),path);
    return target;
  }});
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    here();
    assert.equal(self,ctx.assert,path);
    assert.equal(sealed,true,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(typeof args[1],"function",path);
    assert.equal(args[2],"Assert that "+tag+" fails if this value is not a TypedArray",path);
    const xs = ctx.invalidReceivers;
    assert.equal(xs.length,10,path);
    assert.equal(Object.getPrototypeOf(xs),ctx.Array.prototype,path);
    if (failed===0) {
      for (let i=0;i<5;i++) assert.equal(xs[i],[undefined,null,1,false,""][i],path);
      assert.equal(typeof xs[5],"symbol",path);
      assert.equal(Object.getPrototypeOf(xs[6]),ctx.Array.prototype,path);
      assert.equal(xs[6].length,0,path);
      assert.equal(Object.getPrototypeOf(xs[7]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(xs[7]),[],path);
      assert.equal(Object.getPrototypeOf(xs[8]),ctx.RegExp.prototype,path);
      assert.ok(types.isRegExp(xs[8]),path);
      assert.equal(xs[9],target,path);
      assert.ok(types.isProxy(target),path);
      assert.throws(() => Reflect.apply(index,target,[]),err => err.constructor===ctx.TypeError,path);
    }
    awaiting = {receiver:xs[failed]};
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    assert.ok(captured,path);
    awaiting = captured = undefined;
    assertions++;
    if (++failed===10) {
      block++;
      metadata = completed = compared = failed = 0;
      sealed = cursor = target = undefined;
    }
    return result;
  }});
  return output => {
    assert.equal(output,undefined,path);
    assert.equal(block,20,path);
    assert.equal(pending.size,140,path);
    assert.equal(views.size,160,path);
    assert.equal(buffers.size,160,path);
    const results = rows.reduce((n,xs) => n+1+xs.length,0);
    assert.equal(answers.size,20*results,path);
    assert.equal(errors.size,200,path);
    assert.equal(prepared,undefined,path);
    assert.equal(assertions,spec.probes,path);
    assert.equal(ctx.otherGlobal,peer,path);
  };
});
