import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/add/bigint/good-views.js",{"sha256":"6808ad3883b244fd5919a5a6ced4156abd61ce6fa914ccd234ff60950b31017e","profile":"atomicViews","kind":"add","probes":36}],
  ["test/built-ins/Atomics/add/good-views.js",{"sha256":"5e06c6d3bc9a413cf9953f048c82a4120fec5d649f5243bdb4fa7417aade0f81","profile":"atomicViews","kind":"add","probes":108}],
  ["test/built-ins/Atomics/and/bigint/good-views.js",{"sha256":"e409a6174c210c04ac2154e008256616c4d54d941462368d0d87f10a1245a160","profile":"atomicViews","kind":"and","probes":42}],
  ["test/built-ins/Atomics/and/good-views.js",{"sha256":"ac0dda2116a5aaf6b92cf8d72df5c28936c3946411530c9be9bafc3f405239cd","profile":"atomicViews","kind":"and","probes":126}],
  ["test/built-ins/Atomics/compareExchange/bigint/good-views.js",{"sha256":"592282e92ff0e53cc27a2fb3d83709f274576ec4a372bd861709579345760c75","profile":"atomicViews","kind":"compareExchange","probes":46}],
  ["test/built-ins/Atomics/compareExchange/good-views.js",{"sha256":"52b31840906364b4f186392c43d23c0b92dc4edf77c60a322bf82b3a60b7c9eb","profile":"atomicViews","kind":"compareExchange","probes":138}],
  ["test/built-ins/Atomics/exchange/bigint/good-views.js",{"sha256":"a17b10440d64c1b91b49f0224af1c59dfd0a383008a939bddf0dab84c251dae7","profile":"atomicViews","kind":"exchange","probes":36}],
  ["test/built-ins/Atomics/exchange/good-views.js",{"sha256":"0dbd13fe7287c6ae7e76a8aed4aa49f61e7956b2c484ed4b9f4b817d8c3fc955","profile":"atomicViews","kind":"exchange","probes":108}],
  ["test/built-ins/Atomics/load/bigint/good-views.js",{"sha256":"6d507671518b81e2b6349278b0b90cbef1ff33e44b1f6517b54b3ceb0e150e34","profile":"atomicViews","kind":"load","probes":28}],
  ["test/built-ins/Atomics/load/good-views.js",{"sha256":"c724179d6a0ca188bdc478b51c4d9b06aa6e5a2e8645d0991231beda2026871b","profile":"atomicViews","kind":"load","probes":84}],
  ["test/built-ins/Atomics/or/bigint/good-views.js",{"sha256":"d03884f18d9d04696d49dfbc800a49f7df1e55caf7b1522a409f70882c27b7bf","profile":"atomicViews","kind":"or","probes":42}],
  ["test/built-ins/Atomics/or/good-views.js",{"sha256":"e0963ac156fd9a58075ac97ea57d0e25cca96f685d39fd7585e35b25e701614d","profile":"atomicViews","kind":"or","probes":126}],
  ["test/built-ins/Atomics/sub/bigint/good-views.js",{"sha256":"585de282dbade4f11376c7a886dce57e84f0588ee78f408628dee7fbe6cfa7f0","profile":"atomicViews","kind":"sub","probes":36}],
  ["test/built-ins/Atomics/sub/good-views.js",{"sha256":"130ca2f585d773e3df578d8559918f58f5ae21f2ff5f102fcb01871dfd30384a","profile":"atomicViews","kind":"sub","probes":108}],
  ["test/built-ins/Atomics/xor/bigint/good-views.js",{"sha256":"a03c24684b59a8cc022b9d2f176125d47ec1db5a4ef16e1b60d7d8f25d8ec692","profile":"atomicViews","kind":"xor","probes":42}],
  ["test/built-ins/Atomics/xor/good-views.js",{"sha256":"d68eba97b4898550298c1f36432181a91dc97b3b65f8f11b8b63f7f3a6fb1339","profile":"atomicViews","kind":"xor","probes":126}],
]);

const profiles = new Map([["atomicViews",{
  flags:[],modes:["sloppy","strict"],includes:["testAtomics.js","testTypedArray.js"]
}]]);
const helpers = new Map([...scripts,
  ["testAtomics.js","b8a4586e68cd3af01d1297c1ed19f82c59438c731bf847b3325f81ca4b801f33"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"]
]);
const guard = pinned(cases,profiles,helpers);
export const { permitsEval, verifyEval } = guard;

function watch(obj,name,trap) {
  obj[name] = new Proxy(obj[name],{apply:trap});
}

function assertions(ctx,path,spec,big,onProbe) {
  const clean=noFailure(ctx,path), log=[];
  watch(ctx.assert,"sameValue",(fn,self,args) => {
    assert.equal(args.length,3,path);
    const [actual,expected,label]=args;
    assert.equal(typeof actual,big ? "bigint" : "number",path);
    assert.equal(actual,expected,path);
    assert.equal(typeof label,"string",path);
    const result=Reflect.apply(fn,self,args);
    log.push([actual,expected,label]);
    onProbe?.();
    return result;
  });
  return () => {
    clean();
    assert.equal(log.length,spec.probes,path);
    return log;
  };
}

function snapshot(ctx,path,big,shared,control) {
  const [sab,ab]=new Script("[sab,ab]").runInContext(ctx,{timeout:1000});
  if (shared) assert.equal(sab,shared,path);
  if (control) assert.equal(ab,control,path);
  assert.equal(Object.getPrototypeOf(sab),ctx.SharedArrayBuffer.prototype,path);
  assert.equal(Object.getPrototypeOf(ab),ctx.ArrayBuffer.prototype,path);
  assert.equal(sab.growable,false,path);
  assert.equal(ab.resizable,false,path);
  assert.equal(sab.byteLength,1024,path);
  assert.equal(ab.byteLength,16,path);
  const bytes=[...new ctx.Uint8Array(sab)], privateBytes=[...new ctx.Uint8Array(ab)];
  const width=big ? 8 : 4;
  for (let i=0;i<bytes.length;i++) {
    if (i<32 || i>=32+20*width) assert.equal(bytes[i],0,path);
  }
  for (let i=width;i<16;i++) assert.equal(privateBytes[i],0,path);
  return [bytes,privateBytes];
}

// Retain the generated object and observe coercion on the actual two calls.
// Reading the property by its original object key would add a third conversion.
function generated(ctx,path,ordinal,index) {
  const primitive=[-0,"-0",undefined,NaN,0.5,"0.5",-0.9,null,19];
  const hooks=[],expected=[];
  if (ordinal===7 || ordinal===9 || ordinal===10) {
    assert.equal(Object.getPrototypeOf(index),ctx.Object.prototype,path);
    if (ordinal===7) assert.equal(index.password,"qumquat",path);
    if (ordinal===10) assert.equal(index.valueOf,false,path);
    function hook(key,result) {
      expected.push(key);
      const fn=index[key];
      const own=Object.hasOwn(index,key);
      assert.equal(own,ordinal!==7,path);
      Object.defineProperty(index,key,{configurable:true,writable:true,enumerable:own,
        value:new Proxy(fn,{apply(target,self,args) {
          assert.equal(self,index,path);
          assert.equal(args.length,0,path);
          const value=Reflect.apply(target,self,args);
          assert.equal(value,result,path);
          hooks.push(key);
          return value;
        }})
      });
    }
    if (ordinal===7) {
      hook("valueOf",index);
      hook("toString","[object Object]");
    } else if (ordinal===9) hook("valueOf",0);
    else hook("toString","0");
  } else assert.equal(index,primitive[ordinal],path);
  return {
    index, slot:ordinal===8 ? 19 : 0, events:[],
    checked(twice) { assert.deepEqual(hooks,twice ? [...expected,...expected] : expected,path); }
  };
}

function resultWord(path,name,args,old,narrow) {
  const a=args[2], b=args[3];
  switch (name) {
    case "add": return narrow(old+a);
    case "sub": return narrow(old-a);
    case "and": return narrow(old&a);
    case "or": return narrow(old|a);
    case "xor": return narrow(old^a);
    case "exchange":
    case "store": return narrow(a);
    case "compareExchange": return old===narrow(a) ? narrow(b) : old;
    case "load": return old;
    default: assert.fail(path);
  }
}

function extra(ctx,path,spec,big,probes,expected,storeHooks) {
  const ctors=big ? [ctx.BigInt64Array,ctx.BigUint64Array] :
    [ctx.Int32Array,ctx.Int16Array,ctx.Int8Array,ctx.Uint32Array,ctx.Uint16Array,ctx.Uint8Array];
  const op=spec.kind, helper=big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const zero=big ? 0n : 0, seed=big ? 37n : 37;
  const slots=storeHooks ? Array(big ? 6 : 8).fill(3) : op==="load" ? [3,3,3] :
    op==="compareExchange" ? [8,8,8,3,3,3] : [8,8,3,3,3];
  let count=0, loops=0, lane, shared, control;
  const finish=assertions(ctx,path,spec,big,() => {
    lane.probes++;
    if (lane.current) lane.current.events.push("probe");
    else lane.hooks?.probe(lane.probes);
  });
  watch(ctx,helper,(fn,self,args) => {
    assert.equal(++loops,1,path);
    assert.equal(args.length,3,path);
    assert.deepEqual([...args[2]],["passthrough"],path);
    if (big) assert.equal(args[1],null,path);
    else assert.deepEqual([...args[1]],ctors,path);
    args[0]=new Proxy(args[0],{apply(target,receiver,list) {
      const ctor=ctors[count++];
      assert.equal(list.length,2,path);
      assert.equal(list[0],ctor,path);
      assert.equal(list[1].name,"bound makePassthrough",path);
      const bits=ctor.BYTES_PER_ELEMENT*8;
      const cast=ctor.name.includes("Uint") ? BigInt.asUintN : BigInt.asIntN;
      lane={front:0,probes:0,generators:0, indexLoops:0, constructed:0,
        narrow(v) { const n=cast(bits,BigInt(v)); return big ? n : Number(n); }};
      list[0]=new Proxy(ctor,{construct(orig,a) {
        const first=++lane.constructed===1;
        assert.ok(lane.constructed<=2,path);
        if (first) shared ??= a[0];
        else control ??= a[0];
        assert.equal(a.length,3,path);
        assert.equal(a[0],first ? shared : control,path);
        assert.equal(a[1],first ? 32 : 0,path);
        assert.equal(a[2],first ? 20 : 2,path);
        const result=Reflect.construct(orig,a,orig);
        assert.equal(Object.getPrototypeOf(result),orig.prototype,path);
        assert.equal(result.buffer,a[0],path);
        assert.equal(result.byteOffset,a[1],path);
        assert.equal(result.length,a[2],path);
        if (first) lane.view=result;
        else {
          lane.control=result;
          lane.hooks=storeHooks?.(ctx,path,big,lane);
        }
        return result;
      }});
      const value=Reflect.apply(target,receiver,list);
      assert.equal(lane.constructed,2,path);
      assert.equal(lane.indexLoops,1,path);
      assert.equal(lane.generators,11,path);
      assert.equal(lane.probes,spec.probes/ctors.length,path);
      lane=undefined;
      return value;
    }});
    return Reflect.apply(fn,self,args);
  });
  watch(ctx,"testWithAtomicsInBoundsIndices",(fn,self,args) => {
    assert.equal(++lane.indexLoops,1,path);
    assert.equal(lane.front,slots.length,path);
    assert.equal(lane.probes,spec.probes/ctors.length-11,path);
    lane.hooks?.finish();
    assert.equal(args.length,1,path);
    args[0]=new Proxy(args[0],{apply(target,receiver,list) {
      assert.equal(list.length,1,path);
      const i=lane.generators++;
      list[0]=new Proxy(list[0],{apply(gen,who,a) {
        assert.equal(a.length,1,path);
        assert.equal(a[0],lane.view,path);
        assert.equal(lane.current,undefined,path);
        const index=Reflect.apply(gen,who,a);
        lane.current=generated(ctx,path,i,index);
        return index;
      }});
      const value=Reflect.apply(target,receiver,list);
      assert.deepEqual(lane.current.events,["fill","store",storeHooks ? "load" : op,"probe"],path);
      lane.current=undefined;
      return value;
    }});
    return Reflect.apply(fn,self,args);
  });
  watch(Object.getPrototypeOf(ctx.Int8Array.prototype),"fill",(fn,self,args) => {
    assert.equal(self,lane.view,path);
    assert.deepEqual([...args],[zero],path);
    lane.current.events.push("fill");
    const value=Reflect.apply(fn,self,args);
    assert.equal(value,self,path);
    for (const x of self) assert.equal(x,zero,path);
    return value;
  });
  for (const method of ["store",storeHooks ? "load" : op]) {
    watch(ctx.Atomics,method,(fn,self,args) => {
      const {view,current,narrow,hooks}=lane;
      assert.equal(self,ctx.Atomics,path);
      assert.equal(args[0],view,path);
      assert.equal(args.length,method==="compareExchange" ? 4 : method==="load" ? 2 : 3,path);
      const slot=current ? current.slot : slots[lane.front++];
      assert.ok(Number.isInteger(slot),path);
      assert.equal(args[1],current ? current.index : slot,path);
      if (current) {
        current.events.push(method);
        if (method==="store") assert.equal(args[2],seed,path);
      } else assert.equal(method,op,path);
      const old=view[slot];
      if (current) assert.equal(old,method==="store" ? zero : seed,path);
      const converted=(!current && hooks) ? hooks.before(args[2],lane.front) : undefined;
      const result=Reflect.apply(fn,self,args);
      if (current) current.checked(method!=="store");
      if (converted!==undefined) hooks.returned();
      const used=converted!==undefined ? [view,slot,converted] : args;
      assert.equal(result,method==="store" ? used[2] : old,path);
      assert.equal(view[slot],resultWord(path,method,used,old,narrow),path);
      return result;
    });
  }
  return value => {
    assert.equal(value,undefined,path);
    assert.equal(loops,1,path);
    assert.equal(count,ctors.length,path);
    assert.deepEqual(finish(),probes,path);
    assert.deepEqual(snapshot(ctx,path,big,shared,control),expected,path);
  };
}

export function monitorViews(ctx,row,mode,spec,source,policy,storeHooks) {
  policy.requireSource(row,spec,source);
  const {path}=row, big=path.includes("/bigint/");
  const finish=assertions(ctx,path,spec,big);
  return value => {
    assert.equal(value,undefined,path);
    const probes=finish(), expected=snapshot(ctx,path,big);
    policy.trace(row,mode,spec,source,fresh => extra(fresh,path,spec,big,probes,expected,storeHooks));
  };
}

export const atomicViews=makeObserver(cases,(ctx,row,mode,spec,source) =>
  monitorViews(ctx,row,mode,spec,source,guard));
