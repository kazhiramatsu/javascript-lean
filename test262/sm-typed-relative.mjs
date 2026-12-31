import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";
import { receiverFailures, trapLength } from "./sm-typed-includes.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/at.js",{"sha256":"af0ce7fb77d304c5e2642ad73ab0e49f339c51d991dd1e54a4d552713c2727ba","kind":"at","probes":740,"profile":"smTypedRelative","hosts":1}],
]);

const queries = [
  [[0],0,0], [[0],-1,0],
  [[],0], [[],-1], [[],1],
  [[0,1],0,0], [[0,1],1,1], [[0,1],-2,0], [[0,1],-1,1],
  [[0,1],2], [[0,1],-3], [[0,1],-4], [[0,1],Infinity], [[0,1],-Infinity], [[0,1],NaN,0],
  [[1,2,3],2,3], [[1,2,3],1,2],
];

export const smTypedRelative=makeObserver(cases,(ctx,{path},mode,spec)=>{
  const { all, prototype }=shell(ctx,path);
  const length=Object.getOwnPropertyDescriptor(prototype,"length").get;
  const backing=Object.getOwnPropertyDescriptor(prototype,"buffer").get;
  const hostile=trapLength(ctx,path);
  const views=new Set(), buffers=new Set();
  let row=0, cursor=0, rejected=0, assertions=0;
  let other, pending, prepared, header=false;
  function current() {
    assert.ok(row<20,path);
    assert.equal(ctx.constructor,all[row],path);
    return all[row];
  }
  function view(v,xs) {
    const c=current();
    assert.equal(Object.getPrototypeOf(v),c.prototype,path);
    assert.equal(Reflect.apply(length,v,[]),xs.length,path);
    const b=Reflect.apply(backing,v,[]);
    assert.equal(Object.getPrototypeOf(b),row>=10?ctx.SharedArrayBuffer.prototype:ctx.ArrayBuffer.prototype,path);
    assert.equal(b.byteLength,c.BYTES_PER_ELEMENT*xs.length,path);
    if (row>=10) assert.equal(b,prepared,path);
    else assert.equal(prepared,undefined,path);
    prepared=undefined;
    assert.ok(!views.has(v)&&!buffers.has(b),path);
    views.add(v); buffers.add(b);
    for(let i=0;i<xs.length;i++) assert.equal(v[i],xs[i],path);
  }
  const failures=receiverFailures(ctx,path,"'at'",length,
    v=>{
      assert.equal(cursor,16,path);
      assert.equal(rejected,0,path);
      assert.equal(pending,undefined,path);
      view(v,[]);
    },
    i=>{
      assert.equal(cursor,16,path);
      assert.equal(rejected++,i,path);
      assertions++;
    });
  function tap(realm) {
    const owner=Object.getPrototypeOf(realm.Int8Array.prototype);
    assert.equal(owner.at.name,"at",path);
    assert.equal(owner.at.length,1,path);
    owner.at=new Proxy(owner.at,{apply(fn,self,args) {
      current();
      assert.ok(header,path);
      assert.equal(pending,undefined,path);
      if(failures.active()) {
        assert.equal(realm,ctx,path);
        return failures.invoke(fn,self,args);
      }
      assert.ok(cursor<queries.length,path);
      const [xs,offset,answer]=queries[cursor];
      assert.equal(realm,cursor===15?other:ctx,path);
      if (cursor===15) assert.equal(ctx.at,owner.at,path);
      if (cursor===16) {
        assert.equal(rejected,10,path);
        hostile.check(self);
      } else {
        assert.equal(rejected,0,path);
        assert.equal(Object.hasOwn(self,"length"),false,path);
      }
      view(self,xs);
      assert.equal(args.length,1,path);
      assert.equal(args[0],offset,path);
      const out=Reflect.apply(fn,self,args);
      assert.equal(out,answer,path);
      if(cursor===16) hostile.check(self);
      pending={answer};
      return out;
    }});
  }
  tap(ctx);
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{apply(fn,self,args){
    current();
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    if(!other) {
      other=ctx.otherGlobal;
      assert.notEqual(ctx.ArrayBuffer,other.ArrayBuffer,path);
      tap(other);
    }
    if(!header) {
      assert.equal(args[0],1,path);
      header=true;
    } else if(pending) {
      assert.equal(args[0],pending.answer,path);
      pending=undefined;
      if(++cursor===queries.length) {
        header=false;
        row++;
        cursor=rejected=0;
      }
    } else {
      assert.ok(row>=10,path);
      assert.equal(prepared,undefined,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.SharedArrayBuffer.prototype,path);
      prepared=args[0];
    }
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    assertions++;
    return out;
  }});
  return out=>{
    assert.equal(out,undefined,path);
    assert.equal(row,20,path);
    assert.equal(pending,undefined,path);
    assert.equal(prepared,undefined,path);
    assert.equal(ctx.otherGlobal,other,path);
    assert.equal(assertions,spec.probes,path);
    assert.equal(views.size,360,path);
    assert.equal(buffers.size,360,path);
    failures.finish(200);
    hostile.finish(20);
  };
});
