import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/parseFloat/S15.1.2.3_A1_T7.js",{"sha256":"88a8da4566cdc38774d2b57c6ee2bcf217b51ba6f06429715b81a3fcbf968d01","kind":"float","probes":8,"profile":"numericHooks","name":"parseFloat","assertions":1,"calls":8}],
  ["test/built-ins/parseInt/S15.1.2.2_A1_T7.js",{"sha256":"683ffece380818865067e79d5742be41775032d5ee6e8396d3cdb18ea580deee","kind":"int","probes":8,"profile":"numericHooks","name":"parseInt","assertions":8,"calls":8}],
  ["test/built-ins/parseInt/S15.1.2.2_A3.1_T7.js",{"sha256":"189ade974f65b679346476c4603436022aa78ab1462a9a4aef67cdca938f0181","kind":"base","probes":8,"profile":"numericHooks","name":"parseInt","assertions":8,"calls":14}],
]);

const profile = "numericHooks";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function capture(ctx,path,spec,instrument) {
  const {kind}=spec, base=kind==="base";
  const expected=base ? [3,3,3,3,3,3,"error",true] : [NaN,0,1,1,1,1,"error",true];
  const checked=kind==="float" ? [NaN] : expected;
  const root=ctx.Object.prototype, type=ctx.TypeError.prototype;
  const own=Object.getOwnPropertyDescriptor;
  const objects=new Set(), functions=new Set(), returned=new Set();
  const log=[];
  let trials=0,checks=0,calls=0,comparison=false;
  const object=Symbol("fresh"), abrupt=Symbol("thrown"), self=Symbol("receiver");
  // Own valueOf, own toString, then the method names observed in order.
  const definitions=base ? [
    [2,null,"v"], [2,1,"v"], [2,object,"v"], [2,abrupt,"v"],
    [null,2,"vs"], [object,2,"vs"], [abrupt,2,"v"], [object,object,"vs"]
  ] : [
    [1,null,"s"], [1,0,"s"], [1,object,"sv"], [abrupt,1,"s"],
    [null,1,"s"], [object,1,"s"], [1,abrupt,"s"], [object,object,"sv"]
  ];
  const watch=(holder,key,apply)=>{
    const d=own(holder,key);
    Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
    return ()=>Object.defineProperty(holder,key,d);
  };
  function temporary(o,index,invoke) {
    const [v,s,sequence]=definitions[index];
    assert.equal(Object.getPrototypeOf(o),root,path);
    assert.equal(o,ctx.object,path);
    assert.ok(!objects.has(o) && !returned.has(o),path);
    objects.add(o);
    const keys=[...(v===null ? [] : ["valueOf"]),...(s===null ? [] : ["toString"])];
    assert.deepEqual(Reflect.ownKeys(o),keys,path);
    let seen="";
    const undo=[];
    try {
      for(const [key,body,tag] of [["valueOf",v,"v"],["toString",s,"s"]]) {
        const holder=body===null ? root : o;
        const d=own(holder,key);
        assert.equal(typeof d.value,"function",path);
        assert.deepEqual([d.writable,d.enumerable,d.configurable],[true,body!==null,true],path);
        if(body!==null) {
          assert.ok(!functions.has(d.value),path);
          functions.add(d.value);
          assert.equal(d.value.length,0,path);
        }
        const reply=body===null ? (key==="valueOf" ? self : "[object Object]") : body;
        undo.push(watch(holder,key,(fn,receiver,args)=>{
          assert.equal(receiver,o,path);
          assert.equal(args.length,0,path);
          assert.equal(sequence[seen.length],tag,path);
          seen+=tag;
          let value;
          try { value=Reflect.apply(fn,receiver,args); }
          catch(e) {
            assert.equal(reply,abrupt,path);
            assert.equal(e,"error",path);
            log.push([index,key,"throw"]);
            throw e;
          }
          assert.notEqual(reply,abrupt,path);
          if(reply===object) {
            assert.equal(Object.getPrototypeOf(value),root,path);
            assert.deepEqual(Reflect.ownKeys(value),[],path);
            assert.ok(!returned.has(value) && !objects.has(value),path);
            returned.add(value);
          } else assert.equal(value,reply===self ? o : reply,path);
          log.push([index,key,"return"]);
          return value;
        }));
      }
      return invoke();
    } finally {
      for(const restore of undo.reverse()) restore();
      assert.equal(seen,sequence,path);
    }
  }
  if(instrument) watch(ctx,spec.name,(fn,receiver,args)=>{
    calls++;
    if(comparison) {
      comparison=false;
      assert.deepEqual([...args],["11",2],path);
      const result=Reflect.apply(fn,receiver,args);
      assert.equal(result,3,path);
      return result;
    }
    assert.ok(trials<spec.probes,path);
    const i=trials++;
    assert.equal(checks,kind==="float" ? Math.min(i,1) : i,path);
    assert.equal(args.length,base ? 2 : 1,path);
    if(base) assert.equal(args[0],"11",path);
    let n;
    try { n=temporary(args[base ? 1 : 0],i,()=>Reflect.apply(fn,receiver,args)); }
    catch(e) {
      if(i===6) assert.equal(e,"error",path);
      else if(i===7) assert.equal(Object.getPrototypeOf(e),type,path);
      else throw e;
      throw e;
    }
    assert.ok(i<6,path);
    assert.equal(n,expected[i],path);
    comparison=base;
    return n;
  });
  watch(ctx.assert,"notSameValue",()=>assert.fail("unexpected protected failure: "+path));
  watch(ctx.assert,"sameValue",(fn,receiver,args)=>{
    assert.equal(receiver,ctx.assert,path);
    assert.ok(checks<checked.length,path);
    if(instrument) {
      assert.equal(trials,checks+1,path);
      assert.equal(comparison,false,path);
    }
    assert.equal(args.length,3,path);
    assert.equal(args[0],checked[checks],path);
    assert.equal(args[1],checked[checks],path);
    assert.equal(typeof args[2],"string",path);
    checks++;
    return Reflect.apply(fn,receiver,args);
  });
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(checks,spec.assertions,path);
    assert.ok(Object.hasOwn(ctx,"object"),path);
    assert.equal(Object.getPrototypeOf(ctx.object),root,path);
    assert.deepEqual(Reflect.ownKeys(ctx.object),["valueOf","toString"],path);
    if(instrument) {
      assert.equal(trials,spec.probes,path);
      assert.equal(calls,spec.calls,path);
      assert.equal(comparison,false,path);
      assert.equal(objects.size,8,path);
      assert.equal(functions.size,14,path);
      assert.equal(returned.size,3,path);
      assert.equal(log.length,base ? 11 : 10,path);
      assert.deepEqual(log.filter(row=>row[2]==="throw"),[[6,base?"valueOf":"toString","throw"]],path);
    }
  };
}
function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const numericHooks = makeObserver(cases,monitor);
