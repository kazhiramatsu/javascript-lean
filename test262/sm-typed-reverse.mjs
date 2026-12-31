import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";
import { receiverFailures, trapLength } from "./sm-typed-includes.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/reverse.js",{"sha256":"c98bb02e96ace42724a4556ea7889567448f9a699440eda5188bd38c73bb55ca","kind":"reverse","probes":640,"profile":"smTypedReverse","hosts":1}],
]);

const columns = [[],Array(10).fill(0),[],[1],[1,2],[1,2,3],[1,2,3,4],[1,2,3,4,5],
  [.1,.2,.3],[3,2,1],[1,2,3]];

// The pinned deepEqual helper takes the structural plus iterable path
// for Float16Array. Verify all three projections in this same realm.
export const smTypedReverse = makeObserver(cases,(ctx,{path},mode,spec)=>{
  const { native,all,prototype }=shell(ctx,path);
  const length=Object.getOwnPropertyDescriptor(prototype,"length").get;
  const backing=Object.getOwnPropertyDescriptor(prototype,"buffer").get;
  const iterate=prototype[Symbol.iterator];
  const hostile=trapLength(ctx,path);
  const views=new Set(), buffers=new Set();
  let row=0, cursor=0, rejected=0, assertions=0, header=false;
  let other, pending, prepared, final;

  function current() {
    assert.ok(row<20,path);
    assert.equal(ctx.constructor,all[row],path);
    return all[row];
  }
  function check(v,xs) {
    assert.equal(Reflect.apply(length,v,[]),xs.length,path);
    for(let i=0;i<xs.length;i++) assert.equal(v[i],xs[i],path);
    if(row%10===9) {
      assert.deepEqual(Object.keys(v),xs.map((_,i)=>String(i)),path);
      assert.deepEqual([...Reflect.apply(iterate,v,[])],xs,path);
    }
  }
  function fresh(v,xs) {
    const c=current();
    assert.equal(Object.getPrototypeOf(v),c.prototype,path);
    const b=Reflect.apply(backing,v,[]);
    assert.equal(Object.getPrototypeOf(b),row>=10?ctx.SharedArrayBuffer.prototype:ctx.ArrayBuffer.prototype,path);
    assert.equal(b.byteLength,c.BYTES_PER_ELEMENT*xs.length,path);
    if(row>=10) assert.equal(b,prepared,path);
    else assert.equal(prepared,undefined,path);
    prepared=undefined;
    assert.ok(!views.has(v)&&!buffers.has(b),path);
    views.add(v); buffers.add(b);
    check(v,xs);
    return b;
  }
  const failures=receiverFailures(ctx,path,"reverse",length,
    v=>{
      assert.equal(cursor,10,path);
      assert.equal(rejected,0,path);
      assert.equal(pending,undefined,path);
      fresh(v,[]);
    },
    i=>{
      assert.equal(cursor,10,path);
      assert.equal(rejected++,i,path);
      assertions++;
    });
  function tap(realm) {
    const owner=Object.getPrototypeOf(realm.Int8Array.prototype);
    assert.equal(owner.reverse.name,"reverse",path);
    assert.equal(owner.reverse.length,0,path);
    owner.reverse=new Proxy(owner.reverse,{apply(fn,self,args) {
      current();
      assert.ok(header,path);
      assert.equal(pending,undefined,path);
      assert.equal(args.length,0,path);
      if(failures.active()) {
        assert.equal(realm,ctx,path);
        return failures.invoke(fn,self,args);
      }
      assert.ok(cursor<columns.length,path);
      assert.equal(realm,cursor===9?other:ctx,path);
      if(cursor===9) assert.equal(ctx.reverse,owner.reverse,path);
      if(cursor===10) {
        assert.equal(rejected,10,path);
        hostile.check(self);
      } else {
        assert.equal(rejected,0,path);
        assert.equal(Object.hasOwn(self,"length"),false,path);
      }
      const xs=[...new native[row%10](columns[cursor])];
      const b=fresh(self,xs);
      const out=Reflect.apply(fn,self,args);
      assert.equal(out,self,path);
      assert.equal(Reflect.apply(backing,out,[]),b,path);
      xs.reverse();
      check(out,xs);
      if(cursor===10) {
        hostile.check(out);
        final=out;
        row++;
        cursor=rejected=0;
        header=false;
      } else pending={actual:out,xs};
      return out;
    }});
  }
  tap(ctx);
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{apply(fn,self,args){
    current();
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    assert.ok(header&&row>=10,path);
    assert.equal(prepared,undefined,path);
    assert.equal(Object.getPrototypeOf(args[0]),ctx.SharedArrayBuffer.prototype,path);
    prepared=args[0];
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    assertions++;
    return out;
  }});
  ctx.assert.deepEqual=new Proxy(ctx.assert.deepEqual,{apply(fn,self,args){
    current();
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    if(!other) {
      other=ctx.otherGlobal;
      assert.notEqual(ctx.ArrayBuffer,other.ArrayBuffer,path);
      tap(other);
    }
    if(!header) {
      assert.equal(args[0],0,path);
      assert.equal(args[1],0,path);
      header=true;
    } else {
      assert.ok(cursor<10&&pending,path);
      assert.equal(args[0],pending.actual,path);
      fresh(args[1],pending.xs);
      check(args[0],pending.xs);
      pending=undefined;
      cursor++;
    }
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    assertions++;
    return out;
  }});
  return out=>{
    assert.equal(out,final,path);
    assert.equal(row,20,path);
    assert.equal(pending,undefined,path);
    assert.equal(prepared,undefined,path);
    assert.equal(ctx.otherGlobal,other,path);
    assert.equal(assertions,spec.probes,path);
    assert.equal(views.size,440,path);
    assert.equal(buffers.size,440,path);
    failures.finish(200);
    hostile.finish(20);
  };
});
