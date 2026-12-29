import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/decodeURI/S15.1.3.1_A6_T1.js",{"sha256":"7f99a7dad8c834bd9552cd15e81a370b63846b1bed284b95f2aeac5bcbf4e41d","kind":"decode","probes":8,"profile":"uriHooks","name":"decodeURI"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A6_T1.js",{"sha256":"cd417f77e41ec5c482f700f236e66ce0f9323989d84ccd4cfcecad9187d5c3fc","kind":"decode","probes":8,"profile":"uriHooks","name":"decodeURIComponent"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A6_T1.js",{"sha256":"81a76de02fe6395bdadf4a125d806be87596cff9ddfad86da8eaad2c65fc32f0","kind":"encode","probes":8,"profile":"uriHooks","name":"encodeURI"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A6_T1.js",{"sha256":"b6c508ce5f8a3b2cdeaa7c60789b2695b48bead84c1272801075638cb529e9ff","kind":"encode","probes":8,"profile":"uriHooks","name":"encodeURIComponent"}],
]);

const profile = "uriHooks";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function capture(ctx,path,spec,instrument) {
  const decode=spec.kind==="decode";
  const input=decode?"%5E":"^",expected=decode?"^":"%5E";
  const rendered=decode?"[object Object]":"%5Bobject%20Object%5D";
  const root=ctx.Object.prototype, type=ctx.TypeError.prototype;
  const own=Object.getOwnPropertyDescriptor;
  const objects=new Set(), functions=new Set(), returned=new Set();
  const log=[];
  let calls=0,caught=0;
  const object=Symbol("fresh"), abrupt=Symbol("thrown"), self=Symbol("receiver");
  // Closed own valueOf, own toString and observed order.
  const definitions=[
    [input,null,"s"], ["",input,"s"], [input,object,"sv"], [abrupt,input,"s"],
    [null,input,"s"], [object,input,"s"], [input,abrupt,"s"], [object,object,"sv"]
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
  if(instrument) {
    const nativeTypeError=ctx.TypeError;
    let observed;
    ctx.TypeError=new Proxy(nativeTypeError,{get(fn,k,r) {
      const original=Reflect.get(fn,k,r);
      if(k!==ctx.Symbol.hasInstance) return original;
      return function(e) {
        assert.equal(e,observed,path);
        assert.equal(Object.getPrototypeOf(e),type,path);
        const result=Reflect.apply(original,fn,[e]);
        assert.equal(result,true,path);
        caught++;
        return result;
      };
    }});
    watch(ctx,spec.name,(fn,receiver,args)=>{
      assert.equal(args.length,1,path);
      assert.ok(calls<8,path);
      const index=calls++;
      return temporary(args[0],index,()=>{
        if(index<6) {
          const got=Reflect.apply(fn,receiver,args);
          assert.equal(got,index===0?rendered:expected,path);
          return got;
        }
        let failure;
        try { Reflect.apply(fn,receiver,args); }
        catch(e) { failure=e; }
        if(index===6) assert.equal(failure,"error",path);
        else {
          assert.equal(Object.getPrototypeOf(failure),type,path);
          assert.equal(failure.constructor,nativeTypeError,path);
          observed=failure;
        }
        throw failure;
      });
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(Object.getPrototypeOf(ctx.object),root,path);
    assert.deepEqual(Reflect.ownKeys(ctx.object),["valueOf","toString"],path);
    if(instrument) {
      assert.equal(calls,spec.probes,path);
      assert.equal(caught,1,path);
      assert.equal(objects.size,8,path);
      assert.equal(functions.size,14,path);
      assert.equal(returned.size,3,path);
      assert.equal(log.length,10,path);
      assert.deepEqual(log.filter(row=>row[2]==="throw"),[[6,"toString","throw"]],path);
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

export const uriHooks = makeObserver(cases,monitor);
