import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/slice-species.js",{"sha256":"4065b4a41ffede32fbf1d25518a67bc3adb83c1054e79f6bc3a32b143273b8e9","kind":"slice","probes":260,"profile":"smTypedSpecies"}],
]);

// Wrap the intrinsic inherited getter only. Constructor identities and
// property descriptors on each test receiver are observed in situ.
export function captureSpecies(ctx,path,root) {
  const own=Object.getOwnPropertyDescriptor;
  const original=own(root,Symbol.species);
  assert.equal(typeof original.get,"function",path);
  assert.equal(original.set,undefined,path);
  assert.equal(original.enumerable,false,path);
  assert.equal(original.configurable,true,path);
  let active=false, expected, hits=0;
  const holders=new Set();
  Object.defineProperty(root,Symbol.species,{...original,get:new Proxy(original.get,{
    apply(fn,self,args) {
      assert.equal(active,true,path);
      assert.equal(self,expected,path);
      assert.equal(typeof self,"function",path);
      assert.equal(args.length,0,path);
      assert.equal(hits++,0,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,self,path);
      return result;
    }
  })});
  function data(target,key) {
    const d=own(target,key);
    assert.ok(d?.writable&&d.enumerable&&d.configurable,path);
    return d.value;
  }
  return {
    begin(view,mode,value) {
      assert.equal(active,false,path);
      const assigned=data(view,"constructor");
      if(mode==="holder") {
        assert.equal(Object.getPrototypeOf(assigned),ctx.Object.prototype,path);
        assert.ok(!holders.has(assigned),path);
        holders.add(assigned);
        assert.equal(Reflect.ownKeys(assigned).length,1,path);
        assert.equal(data(assigned,Symbol.species),value,path);
      } else {
        assert.equal(assigned,value,path);
        if(mode==="direct") {
          assert.equal(Object.getPrototypeOf(value),root,path);
          assert.equal(own(value,Symbol.species),undefined,path);
        }
      }
      expected=mode==="direct"?value:undefined;
      hits=0;
      active=true;
    },
    end() {
      assert.equal(active,true,path);
      assert.equal(hits,expected===undefined?0:1,path);
      active=false;
    },
    finish() {
      assert.equal(active,false,path);
    }
  };
}

export const smTypedSpecies=makeObserver(cases,(ctx,{path},mode,spec)=>{
  const {native,root,prototype}=shell(ctx,path);
  const species=captureSpecies(ctx,path,root);
  const length=Object.getOwnPropertyDescriptor(prototype,"length").get;
  const buffer=Object.getOwnPropertyDescriptor(prototype,"buffer").get;
  const iterate=prototype[Symbol.iterator];
  assert.equal(Symbol.species in ctx.Math.sin,false,path);
  const tasks=[];
  for(const c of native) {
    tasks.push([c,"undefConstructor",2,1,c,"plain",undefined],
      [c,null,0,123,null,"plain","not a constructor"],
      [c,"mathConstructor",8,4,c,"plain",ctx.Math.sin],
      [c,"undefSpecies",2,1,c,"holder",undefined],
      [c,"nullSpecies",2,1,c,"holder",null]);
    for(const d of native) {
      tasks.push([c,"modifiedConstructor",2,1,d,"direct",d],
        [c,"modifiedSpecies",2,1,d,"holder",d]);
    }
    tasks.push([c,null,0,123,null,"holder","not a constructor"]);
  }
  assert.equal(tasks.length,spec.probes,path);
  const views=new Set(), storage=new Set();
  function fresh(v,k,n,assigned=false) {
    assert.equal(Object.getPrototypeOf(v),k.prototype,path);
    const b=Reflect.apply(buffer,v,[]);
    assert.equal(Object.getPrototypeOf(b),ctx.ArrayBuffer.prototype,path);
    assert.equal(b.byteLength,k.BYTES_PER_ELEMENT*n,path);
    assert.ok(!views.has(v)&&!storage.has(b),path);
    views.add(v);
    storage.add(b);
    contents(v,n,assigned);
  }
  function contents(v,n,assigned) {
    assert.equal(Reflect.apply(length,v,[]),n,path);
    for(let i=0;i<n;i++) assert.equal(v[i],0,path);
    const keys=Array.from({length:n},(_,i)=>String(i));
    // Assignment shadows the inherited constructor with an enumerable
    // own property. Neither fresh result acquires that property.
    if(assigned) keys.push("constructor");
    assert.deepEqual(Object.keys(v),keys,path);
    assert.deepEqual([...Reflect.apply(iterate,v,[])],Array(n).fill(0),path);
  }
  let cursor=0, pending, catching=false, failure;
  prototype.slice=new Proxy(prototype.slice,{apply(fn,self,args) {
    assert.equal(pending,undefined,path);
    assert.equal(failure,undefined,path);
    const [c,name,n,start,k,choice,v]=tasks[cursor];
    assert.equal(ctx.constructor,c,path);
    assert.equal(catching,k===null,path);
    if(name!==null) assert.equal(self,ctx[name],path);
    if(name?.startsWith("modified")) assert.equal(ctx.constructor2,k,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],start,path);
    fresh(self,c,n,true);
    species.begin(self,choice,v);
    let result;
    try {
      result=Reflect.apply(fn,self,args);
    } catch(error) {
      if(k!==null) throw error;
      assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
      failure=error;
      throw error;
    } finally {
      species.end();
      contents(self,n,true);
    }
    assert.ok(k,path);
    fresh(result,k,n-start);
    pending=result;
    return result;
  }});
  ctx.assert.deepEqual=new Proxy(ctx.assert.deepEqual,{apply(fn,self,args) {
    const [,,n,start,k]=tasks[cursor];
    assert.equal(args.length,2,path);
    assert.ok(pending,path);
    assert.equal(args[0],pending,path);
    fresh(args[1],k,n-start);
    const result=Reflect.apply(fn,self,args);
    pending=undefined;
    cursor++;
    return result;
  }});
  ctx.assert.throws=new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    const [,,,,k,choice]=tasks[cursor];
    assert.equal(k,null,path);
    assert.equal(catching,false,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(args.length,choice==="plain"?3:2,path);
    assert.equal(failure,undefined,path);
    catching=true;
    const result=Reflect.apply(fn,self,args);
    assert.ok(failure,path);
    catching=false;
    failure=undefined;
    cursor++;
    return result;
  }});
  return output=>{
    species.finish();
    assert.equal(cursor,spec.probes,path);
    assert.equal(failure,undefined,path);
    assert.equal(pending,undefined,path);
    assert.equal(catching,false,path);
    assert.equal(views.size,740,path);
    assert.equal(storage.size,740,path);
    assert.equal(output,undefined,path);
  };
});
