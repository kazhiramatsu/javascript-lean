import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/isFinite/return-abrupt-from-tonumber-number-symbol.js",{"sha256":"3b3e8b8e52fa2f2e2735eeafdb105cdd39302be39a6053bfb14eb46003479c84","kind":"symbol","probes":1,"profile":"numericGlobals","name":"isFinite"}],
  ["test/built-ins/isFinite/return-abrupt-from-tonumber-number.js",{"sha256":"9871fa3a1432142028bc0191c11cdd0cf8486b423854dc068988645c8a76c34f","kind":"ordinary","probes":2,"profile":"numericGlobals","name":"isFinite"}],
  ["test/built-ins/isFinite/toprimitive-call-abrupt.js",{"sha256":"88687df6ec39c90f06d154a20d70e44aa1f6195f30be748bf227fcfcccf5e44a","kind":"throw","probes":1,"profile":"numericGlobals","name":"isFinite"}],
  ["test/built-ins/isFinite/toprimitive-get-abrupt.js",{"sha256":"8621a6e41a87ca3d27790da66c3d81c7b0e3eee6cb4700bcdafa0464e6aff85b","kind":"get","probes":1,"profile":"numericGlobals","name":"isFinite"}],
  ["test/built-ins/isFinite/toprimitive-not-callable-throws.js",{"sha256":"a9e58c164b64bb3ecfb1d35c91f67c97d22e4eeda1f109be7bb7a9d050e0bbf0","kind":"invalid","probes":5,"profile":"numericGlobals","name":"isFinite"}],
  ["test/built-ins/isFinite/toprimitive-result-is-object-throws.js",{"sha256":"4ce015bcd5b847ba3b1b8b98f0eb081d125de3a133ad79e71d3aaa8a6a37c4f4","kind":"object","probes":1,"profile":"numericGlobals","name":"isFinite"}],
  ["test/built-ins/isFinite/toprimitive-result-is-symbol-throws.js",{"sha256":"b78bc4070cefdc76917f033dde934f5bea1d205e9ff63f8a8267b50f65b65914","kind":"returnsSymbol","probes":1,"profile":"numericGlobals","name":"isFinite"}],
  ["test/built-ins/isFinite/toprimitive-valid-result.js",{"sha256":"5698afc277eafe599165a3ea2864f066aa8498826475e3f1ae0edfa0756aa74a","kind":"counts","probes":12,"profile":"numericGlobals","name":"isFinite"}],
  ["test/built-ins/isNaN/return-abrupt-from-tonumber-number.js",{"sha256":"27eb3f288d0cf6416f9fc6c6ab8d0cba63b355e9e3727e2dab0f939e2785a880","kind":"ordinary","probes":2,"profile":"numericGlobals","name":"isNaN"}],
  ["test/built-ins/isNaN/toprimitive-call-abrupt.js",{"sha256":"fb9427b893832d00160c2ceaf437e831ec9dfca2b8c2611e01a5044291437e04","kind":"throw","probes":1,"profile":"numericGlobals","name":"isNaN"}],
  ["test/built-ins/isNaN/toprimitive-get-abrupt.js",{"sha256":"1f4d595493b0de7165fef05f5f09972c3288d557ff393acede3d69c321ad463c","kind":"get","probes":1,"profile":"numericGlobals","name":"isNaN"}],
  ["test/built-ins/isNaN/toprimitive-not-callable-throws.js",{"sha256":"dd4971cd6073ae6bad1112d68105510ce898bb8d14ae33e3c336ef9e94d15b5c","kind":"invalid","probes":5,"profile":"numericGlobals","name":"isNaN"}],
  ["test/built-ins/isNaN/toprimitive-result-is-object-throws.js",{"sha256":"469f3bf3c85a986ef38e831dce025ac0be66d884d94a154c2389f11c9203f10c","kind":"object","probes":1,"profile":"numericGlobals","name":"isNaN"}],
  ["test/built-ins/isNaN/toprimitive-result-is-symbol-throws.js",{"sha256":"c0d04e8c8ce9b231595ee5f0da2038d8eaad2d857e67415c1fbb06553c5e2c65","kind":"returnsSymbol","probes":1,"profile":"numericGlobals","name":"isNaN"}],
  ["test/built-ins/isNaN/toprimitive-valid-result.js",{"sha256":"9752021cf5c178071ec34b21fc344d700da668784bf2dfa52d66e5838c032bdd","kind":"counts","probes":10,"profile":"numericGlobals","name":"isNaN"}],
]);

const profile = "numericGlobals";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function capture(ctx,path,spec,instrument) {
  const {name,kind}=spec, counting=kind==="counts", finite=name==="isFinite";
  const values=finite ? [42,"42",true,false,Infinity,-Infinity]
    : [42,"this is not a number",true,false,NaN];
  const answers=finite ? [true,true,true,true,false,false] : [false,true,false,false,true];
  const key=ctx.Symbol.toPrimitive;
  const own=Object.getOwnPropertyDescriptor;
  const ctor=["ordinary","get","throw"].includes(kind) ? ctx.Test262Error : ctx.TypeError;
  const invalid=[42,"",true,key];
  const probes=counting ? values.length : spec.probes;
  let checks=0,calls=0,hookCalls=0,raised,active,returned,inside=false,defined=0;
  const exceptions=new Set(), closures=new Set();
  const events=[];
  function watch(holder,prop,apply) {
    const d=own(holder,prop);
    Object.defineProperty(holder,prop,{...d,value:new Proxy(d.value,{apply})});
  }
  const fail=()=>assert.fail("Unexpected fallback method: "+path);
  function counted(f) {
    assert.equal(typeof f,"function",path);
    assert.ok(!closures.has(f),path);
    closures.add(f);
  }
  function invoke(kind,fn,self,args) {
    assert.equal(self,active,path);
    assert.deepEqual([...args],kind==="exotic" ? ["number"] : [],path);
    events.push(kind);
    hookCalls++;
    try {
      returned=Reflect.apply(fn,self,args);
      return returned;
    } catch(e) {
      raised=e;
      throw e;
    }
  }
  if (counting) {
    watch(ctx.assert,"sameValue",(fn,self,args)=>{
      const step=Math.floor(checks/2);
      assert.ok(step<values.length,path);
      const expected=checks%2 ? 1 : answers[step];
      assert.equal(args.length,3,path);
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      assert.equal(ctx.called,1,path);
      if(instrument) assert.equal(calls,step+1,path);
      checks++;
      return Reflect.apply(fn,self,args);
    });
  } else {
    watch(ctx.assert,"throws",(fn,self,args)=>{
      assert.equal(args[0],ctor,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(inside,false,path);
      if (instrument) assert.equal(calls,checks,path);
      let observed;
      args[1]=new Proxy(args[1],{apply(cb,receiver,params) {
        inside=true;
        try { return Reflect.apply(cb,receiver,params); }
        catch(e) { observed=e; throw e; }
        finally { inside=false; }
      }});
      const out=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(observed),ctor.prototype,path);
      assert.ok(!exceptions.has(observed),path);
      exceptions.add(observed);
      if(instrument) {
        assert.equal(calls,checks+1,path);
        assert.equal(observed,raised,path);
      }
      checks++;
      return out;
    });
  }
  if (instrument) {
    if (kind==="get") watch(ctx.Object,"defineProperty",(fn,self,args)=>{
      assert.equal(++defined,1,path);
      const [o,k,d]=args;
      assert.equal(k,key,path);
      counted(d.get);
      d.get=new Proxy(d.get,{apply:(fn,rec,argv)=>invoke("get",fn,rec,argv)});
      const out=Reflect.apply(fn,self,args);
      assert.equal(out,o,path);
      assert.deepEqual(own(out,key),{get:d.get,set:undefined,enumerable:false,configurable:false},path);
      return out;
    });
    watch(ctx,name,(fn,self,args)=>{
      const i=calls++, arg=args[0];
      assert.ok(i<probes,path);
      assert.equal(args.length,1,path);
      assert.equal(inside,!counting,path);
      assert.equal(checks,counting ? i*2 : i,path);
      raised=returned=undefined;
      active=arg;
      events.length=0;
      let expected=[];
      if(kind==="symbol") {
        assert.equal(typeof arg,"symbol",path);
        assert.equal(arg,ctx.s,path);
        assert.equal(arg.description,"1",path);
        assert.notEqual(arg,key,path);
      } else {
        assert.equal(arg,kind==="ordinary" ? i===0 ? ctx.obj1 : ctx.obj2 : ctx.obj,path);
        assert.equal(Object.getPrototypeOf(arg),ctx.Object.prototype,path);
        if(kind==="ordinary") {
          const k=i===0 ? "valueOf" : "toString";
          counted(arg[k]);
          watch(arg,k,(f,r,a)=>invoke(k,f,r,a));
          expected=[k];
          if(i===1) {
            expected.unshift("valueOf");
            assert.equal(own(arg,"valueOf"),undefined,path);
            // Observe only the inherited dispatch on the selected receiver.
            watch(ctx.Object.prototype,"valueOf",(f,r,a)=>r===arg ?
              invoke("valueOf",f,r,a) : Reflect.apply(f,r,a));
          }
        } else if(kind==="get") {
          expected=["get"];
        } else {
          const desc=own(arg,key);
          assert.ok(desc.writable && desc.enumerable && desc.configurable,path);
          if(kind==="invalid") {
            if(i<4) assert.equal(desc.value,invalid[i],path);
            else {
              assert.equal(Object.getPrototypeOf(desc.value),ctx.Object.prototype,path);
              assert.deepEqual(Reflect.ownKeys(desc.value),[],path);
            }
          } else {
            if(counting && i===0) {
              for (const k of ["valueOf","toString"]) watch(arg,k,fail);
            }
            if(counting) assert.equal(ctx.called,0,path);
            counted(desc.value);
            watch(arg,key,(f,r,a)=>invoke("exotic",f,r,a));
            expected=["exotic"];
          }
        }
      }
      let value,err;
      try { value=Reflect.apply(fn,self,args); }
      catch (e) { err=e; }
      active=undefined;
      assert.deepEqual(events,expected,path);
      if(counting) {
        assert.equal(err,undefined,path);
        assert.equal(ctx.called,1,path);
        assert.equal(returned,values[i],path);
        assert.equal(value,answers[i],path);
        return value;
      }
      assert.equal(Object.getPrototypeOf(err),ctor.prototype,path);
      if(ctor===ctx.Test262Error) {
        assert.equal(err,raised,path);
        assert.equal(err.message,"",path);
      } else {
        assert.equal(raised,undefined,path);
        raised=err;
      }
      if(kind==="returnsSymbol") assert.equal(returned,key,path);
      if(kind==="object") {
        assert.equal(Object.getPrototypeOf(returned),ctx.Array.prototype,path);
        assert.deepEqual([...returned],[42],path);
      }
      throw err;
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(checks,spec.probes,path);
    assert.equal(exceptions.size,counting ? 0 : probes,path);
    if(counting) assert.equal(ctx.called,1,path);
    if(instrument) {
      assert.equal(calls,probes,path);
      assert.equal(defined,kind==="get" ? 1 : 0,path);
      assert.equal(hookCalls,kind==="ordinary" ? 3 :
        kind==="invalid" || kind==="symbol" ? 0 : probes,path);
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

export const numericGlobals = makeObserver(cases,monitor);
