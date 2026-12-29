import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/isFinite/S15.1.2.5_A2.6.js",{"sha256":"aaf37da7f09b3bc14aa59d832706eecb7bd700d665a66c60a8c0de6337792cc1","kind":"prototype","probes":1,"profile":"numericBinding","name":"isFinite"}],
  ["test/built-ins/isFinite/S15.1.2.5_A2.7.js",{"sha256":"f1399f3d7558de9d7c63b50f83d4e97aba88f831adb4816f40a0728762a3d6d8","kind":"new","probes":1,"profile":"numericBinding","name":"isFinite"}],
  ["test/built-ins/isFinite/prop-desc.js",{"sha256":"10ec3059d50cf80939bc905423f63e5ce8c7f3ad673f390c613854277413a827","kind":"property","probes":1,"profile":"numericBindingProperty","name":"isFinite"}],
  ["test/built-ins/isNaN/S15.1.2.4_A2.6.js",{"sha256":"4cccdbb2a5cca52f5373cd5b633689c0936477c2b221dbdc2fdbc92dcdce89ba","kind":"prototype","probes":1,"profile":"numericBinding","name":"isNaN"}],
  ["test/built-ins/isNaN/S15.1.2.4_A2.7.js",{"sha256":"3e4e135fc421e50c85bea592f4e5c08632a7dc18a40b7bd7587314adb893ceb1","kind":"new","probes":1,"profile":"numericBinding","name":"isNaN"}],
  ["test/built-ins/isNaN/prop-desc.js",{"sha256":"b949f3ba0254c3906136a71d78fabf6a2718868ceff9c0457ff5acf9aca7e483","kind":"property","probes":1,"profile":"numericBindingProperty","name":"isNaN"}],
  ["test/built-ins/parseFloat/S15.1.2.3_A7.5.js",{"sha256":"8b225bc49097b08c5fedf7af02d598517feeb8a921147feb523bdb371916950b","kind":"for-in","probes":1,"profile":"numericBinding","name":"parseFloat"}],
  ["test/built-ins/parseFloat/S15.1.2.3_A7.6.js",{"sha256":"71e7d0d4dc04afcfdee89d245a3dadd0b7d666adfba60ec7198c5db07edacf7d","kind":"if","probes":1,"profile":"numericBinding","name":"parseFloat"}],
  ["test/built-ins/parseFloat/S15.1.2.3_A7.7.js",{"sha256":"3c569c1af0b1a053852afca5ed1e3640586983644e1386bcef51d45b72a310aa","kind":"catch","probes":1,"profile":"numericBinding","name":"parseFloat"}],
  ["test/built-ins/parseFloat/prop-desc.js",{"sha256":"b13cf1fe268d3d0dbf6d4362bb071f0569ecc54101610583dfad8a318c2ea726","kind":"property","probes":1,"profile":"numericBindingProperty","name":"parseFloat"}],
  ["test/built-ins/parseInt/S15.1.2.2_A9.5.js",{"sha256":"58e3c51e7e0e9796966931a826f7c3ba58ea7275535d0015be646a3e72c3526f","kind":"enum","probes":2,"profile":"numericBinding","name":"parseInt"}],
  ["test/built-ins/parseInt/S15.1.2.2_A9.6.js",{"sha256":"ef7361030b690911ab11216a662b928bf4227312d1c2e5f35d988aa7adc56b2d","kind":"own","probes":1,"profile":"numericBinding","name":"parseInt"}],
  ["test/built-ins/parseInt/prop-desc.js",{"sha256":"92631ef05b93bd41f06bb1404cde2cb8237839e635ac47947a97e7f6ac69a1db","kind":"property","probes":1,"profile":"numericBindingProperty","name":"parseInt"}],
]);

const core = "numericBinding", property = core+"Property";
const guards = new Map([core,property].map(profile => {
  const helpers = new Map(scripts), includes=[];
  if (profile === property) {
    includes.push("propertyHelper.js");
    helpers.set("propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e");
  }
  const rows = select(cases,profile);
  const profiles = new Map([[profile,{includes,modes:["sloppy","strict"],flags:[]}]]);
  return [profile,pinned(rows,profiles,helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

export function permitsEval(row,profile) {
  return guards.get(profile)?.permitsEval(row,profile) ?? false;
}

function capture(ctx,path,spec,instrument) {
  const {name,kind}=spec, n=name==="parseInt" ? 2 : 1;
  const own=Object.getOwnPropertyDescriptor, proto=Object.getPrototypeOf;
  const fn=ctx[name], nativeTypeError=ctx.TypeError;
  assert.equal(typeof fn,"function",path);
  assert.equal(proto(fn),ctx.Function.prototype,path);
  const binding=own(ctx,name);
  assert.deepEqual(binding,{value:fn,writable:true,enumerable:false,configurable:true},path);
  const fields=new Map();
  for(const [field,value] of [["name",name],["length",n]]) {
    const d=own(fn,field);
    assert.deepEqual(d,{value,writable:false,enumerable:false,configurable:true},path);
    fields.set(field,d);
  }
  assert.equal(own(fn,"prototype"),undefined,path);
  assert.equal(fn.prototype,undefined,path);
  let seen=0, reads=0, caught=0;
  const probes=[];
  function watch(target,key,apply) {
    const d=own(target,key);
    Object.defineProperty(target,key,{...d,value:new Proxy(d.value,{apply})});
  }
  if (kind==="property") {
    watch(ctx,"verifyPrimordialCallableProperty",(f,self,args)=>{
      assert.equal(args.length,4,path);
      assert.equal(args[0],ctx,path);
      assert.deepEqual([...args].slice(1),[name,name,n],path);
      seen++;
      return Reflect.apply(f,self,args);
    });
    if(instrument) watch(ctx,"verifyPrimordialProperty",(f,self,args)=>{
      const [obj,prop,descriptor]=args;
      assert.equal(obj,prop===name ? ctx : fn,path);
      assert.deepEqual({...descriptor},prop===name ? binding : fields.get(prop),path);
      const ok=Reflect.apply(f,self,args);
      assert.equal(ok,true,path);
      assert.ok(!Object.hasOwn(obj,prop),path);
      probes.push(prop);
      return ok;
    });
  } else if (kind==="new") {
    watch(ctx.assert,"throws",(f,self,args)=>{
      assert.equal(args.length,2,path);
      assert.equal(args[0],nativeTypeError,path);
      let failure;
      args[1]=new Proxy(args[1],{apply(cb,receiver,params){
        try { return Reflect.apply(cb,receiver,params); }
        catch(error) { failure=error; throw error; }
      }});
      const value=Reflect.apply(f,self,args);
      assert.equal(proto(failure),nativeTypeError.prototype,path);
      seen++;
      return value;
    });
  } else if(["prototype","own","enum"].includes(kind)) {
    const expected=kind==="prototype" ? [undefined] : kind==="own" ? [false] : [false,true];
    watch(ctx.assert,"sameValue",(f,self,args)=>{
      assert.ok(seen<expected.length,path);
      assert.equal(args[0],expected[seen],path);
      assert.equal(args[1],expected[seen++],path);
      return Reflect.apply(f,self,args);
    });
  }
  if(instrument) {
    // Checking the original function as newTarget cannot invoke its body.
    let failure;
    try { ctx.Reflect.construct(ctx.Object,[],fn); }
    catch(error) { failure=error; }
    assert.equal(proto(failure),nativeTypeError.prototype,path);
    if(kind==="if" || kind==="prototype") {
      ctx[name]=new Proxy(fn,{get(f,k,r) {
        assert.equal(k,"prototype",path);
        reads++;
        return Reflect.get(f,k,r);
      }});
    }
    if(kind==="catch") {
      ctx.TypeError=new Proxy(nativeTypeError,{get(f,k,r) {
        if(k!==ctx.Symbol.hasInstance) return Reflect.get(f,k,r);
        const original=Reflect.get(f,k,r);
        return function(e) {
          assert.equal(proto(e),nativeTypeError.prototype,path);
          caught++;
          return Reflect.apply(original,f,[e]);
        };
      }});
    }
  }
  return result=>{
    assert.equal(result,undefined,path);
    if(kind==="property") {
      assert.equal(Object.hasOwn(ctx,name),false,path);
      for(const field of fields.keys()) assert.equal(Object.hasOwn(fn,field),false,path);
      if(instrument) assert.deepEqual(probes,[name,"name","length"],path);
    } else {
      if(kind==="enum" || kind==="for-in") {
        assert.equal(ctx.result,true,path);
        assert.ok(!Object.keys(ctx).includes(name),path);
        assert.notEqual(ctx.p,name,path);
        if(kind==="for-in") seen++;
      }
      if(kind==="if") {
        assert.equal(fn.prototype,undefined,path);
        seen++;
      }
      if(kind==="catch") {
        assert.equal(proto(nativeTypeError.prototype),ctx.Error.prototype,path);
        seen++;
      }
      if(instrument) {
        assert.equal(reads,kind==="if" || kind==="prototype" ? 1 : 0,path);
        assert.equal(caught,kind==="catch" ? 1 : 0,path);
      }
    }
    assert.equal(seen,spec.probes,path);
  };
}
function monitor(ctx,row,mode,spec,source) {
  const guard = guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const numericBinding = makeObserver(select(cases,core),monitor);
export const numericBindingProperty = makeObserver(select(cases,property),monitor);
