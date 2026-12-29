import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/decodeURI/S15.1.3.1_A5.1.js",{"sha256":"ecc01e30ab237d6033243d67d638fe09219b18d2e7c8d60e4396ccb6d2ccd607","kind":"lengthLoop","probes":1,"profile":"uriBinding","name":"decodeURI"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A5.2.js",{"sha256":"22e601314db85941ee0a8b4f7022db042d9d935c360574fffb8353c52468abd3","kind":"deletion","probes":4,"profile":"uriBinding","name":"decodeURI"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A5.3.js",{"sha256":"497f6d431470a7c70e9740057611881d3b3232614448e27ef4c4728acc4db9f8","kind":"readonly","probes":6,"profile":"uriBindingProperty","name":"decodeURI"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A5.4.js",{"sha256":"2b3142cfd1210502b3396b3fe454e554ac19377701e4b4229a244f1b8b9da9c8","kind":"arity","probes":1,"profile":"uriBinding","name":"decodeURI"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A5.5.js",{"sha256":"94e5e3a9d451d178b2b10f9377946c674ce35f8edd8285c1daf427114e40f5bc","kind":"globalLoop","probes":1,"profile":"uriBinding","name":"decodeURI"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A5.6.js",{"sha256":"7e8ac075f4cb1c8e69c19f13ed90110850f82109b3a24d7ba2407a4a885fc695","kind":"prototype","probes":1,"profile":"uriBinding","name":"decodeURI"}],
  ["test/built-ins/decodeURI/S15.1.3.1_A5.7.js",{"sha256":"a3d2c8be9d3b9da642f9155fc3428f183e2ca5f29fb78ae18f1ae8fee5a689d9","kind":"construction","probes":1,"profile":"uriBinding","name":"decodeURI"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A5.1.js",{"sha256":"ee69c480c5531d426c62269be04bda6d5c48d0f1589a1ba7120a74178be5bae0","kind":"lengthLoop","probes":1,"profile":"uriBinding","name":"decodeURIComponent"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A5.2.js",{"sha256":"9dfa1388474a73f9983efde635b097596dcc7e950172e23ce9b4556adee3f269","kind":"deletion","probes":4,"profile":"uriBinding","name":"decodeURIComponent"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A5.3.js",{"sha256":"b95bc4d7a121d4adab9bdf16ffe579b872812d2cf59f73dedb52ba47e9da6810","kind":"readonly","probes":6,"profile":"uriBindingProperty","name":"decodeURIComponent"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A5.4.js",{"sha256":"13ccf8933d368bd742c0a0150cf12f9bf876f4bdb17854caca188d7be24e5d2c","kind":"arity","probes":1,"profile":"uriBinding","name":"decodeURIComponent"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A5.5.js",{"sha256":"abd1e30b8053920a9dcd8585784163cdfe4a64cc34ce76e71360e31733cb19cc","kind":"globalLoop","probes":1,"profile":"uriBinding","name":"decodeURIComponent"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A5.6.js",{"sha256":"a5e48bec4b8edadba793c254759d64daca70ade4d343db7d94031e1c416c9c70","kind":"prototype","probes":1,"profile":"uriBinding","name":"decodeURIComponent"}],
  ["test/built-ins/decodeURIComponent/S15.1.3.2_A5.7.js",{"sha256":"52bdbe8ccd22dbc1c0531b60fd0516ca18c4fc0fc71ff388a4b3fb2d8abd42cb","kind":"construction","probes":1,"profile":"uriBinding","name":"decodeURIComponent"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A5.1.js",{"sha256":"1ff5075ddd12d9647402c1f2ec0fe445b4dda91226bf8be53edabc9ff40a2981","kind":"lengthLoop","probes":1,"profile":"uriBinding","name":"encodeURI"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A5.2.js",{"sha256":"75bc45621273f0a6fa541494c26a5a5ce920cbaf5f344f73728ad1b6b6bf2d6d","kind":"deletion","probes":4,"profile":"uriBinding","name":"encodeURI"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A5.3.js",{"sha256":"75d99c6d83c5c836fbe0403e209431a49832e02e50b8f2d94877b8c4caf52fac","kind":"readonly","probes":6,"profile":"uriBindingProperty","name":"encodeURI"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A5.4.js",{"sha256":"816885096ed52deae5a12b54738c0ec1e0b50c2ce6204a7c998adf3f1818431e","kind":"arity","probes":1,"profile":"uriBinding","name":"encodeURI"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A5.5.js",{"sha256":"68d6f3f36a8e496e7d5a84e417b3d1678b2d5ebadd515998a16284d856b12d1f","kind":"globalLoop","probes":1,"profile":"uriBinding","name":"encodeURI"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A5.6.js",{"sha256":"d4cd6a6db7e372982e160eb4537c9102c2c8e42a29c63e57a31de6b16142d9d6","kind":"prototype","probes":1,"profile":"uriBinding","name":"encodeURI"}],
  ["test/built-ins/encodeURI/S15.1.3.3_A5.7.js",{"sha256":"42593a42e460d4cd320a697d7cd090747ae621fe2d9d443787112955681dc383","kind":"construction","probes":1,"profile":"uriBinding","name":"encodeURI"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A5.1.js",{"sha256":"c56310eb2c61327de9a0e87d013cc91991610c2a1bf366a5ef547bcb3db05aa4","kind":"lengthLoop","probes":1,"profile":"uriBinding","name":"encodeURIComponent"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A5.2.js",{"sha256":"889a12800681e78a8731a793d7bcd07392ce9b3161064923137f7e622dd23a43","kind":"deletion","probes":4,"profile":"uriBinding","name":"encodeURIComponent"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A5.3.js",{"sha256":"a702ba4c128ed3e954bd05104dbca215f45bfa7f1ce48b984d51bd916bfdbe89","kind":"readonly","probes":6,"profile":"uriBindingProperty","name":"encodeURIComponent"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A5.4.js",{"sha256":"86385c3fc160b184eb2bec996135ee9d40d9ee763e6447cb9efe84fa6823c4e6","kind":"arity","probes":1,"profile":"uriBinding","name":"encodeURIComponent"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A5.5.js",{"sha256":"5c89863e64e57349a8fd50eb3d821923799687d6bc393ad721a87c38f7e91b97","kind":"globalLoop","probes":1,"profile":"uriBinding","name":"encodeURIComponent"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A5.6.js",{"sha256":"d5781782e95a3360a1f39c2bc03c8327c8abfe63fe33aa8d045e9da57e4e3d10","kind":"prototype","probes":1,"profile":"uriBinding","name":"encodeURIComponent"}],
  ["test/built-ins/encodeURIComponent/S15.1.3.4_A5.7.js",{"sha256":"be4d2d8c833d5698a3d869a9b5ace40ea97499e8c734ca5aa91868a00c817e0a","kind":"construction","probes":1,"profile":"uriBinding","name":"encodeURIComponent"}],
]);

const core = "uriBinding", property = core+"Property";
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
  const {name,kind}=spec, n=1;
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
  const inherited=own(ctx.Function.prototype,"length");
  assert.deepEqual(inherited,{value:0,writable:false,enumerable:false,configurable:true},path);
  const trace=[];
  const watched=kind==="globalLoop"?name:"length";
  const looping=kind==="globalLoop" || kind==="lengthLoop";
  if(instrument) {
    let failure;
    try { ctx.Reflect.construct(ctx.Object,[],fn); }
    catch(error) { failure=error; }
    assert.equal(proto(failure),nativeTypeError.prototype,path);
    if(looping) {
      track(ctx.Object.prototype,"propertyIsEnumerable",(f,self,args)=>{
        const test=Reflect.apply(f,self,args);
        if(self===(kind==="globalLoop"?ctx:fn)) {
          assert.deepEqual([...args],[watched],path);
          assert.equal(test,false,path);
          trace.push("hidden");
        }
        return test;
      });
    } else if(kind==="construction") {
      ctx.TypeError=new Proxy(nativeTypeError,{get(f,k,r) {
        const original=Reflect.get(f,k,r);
        if(k!==ctx.Symbol.hasInstance) return original;
        return function(e) {
          assert.equal(proto(e),nativeTypeError.prototype,path);
          const yes=Reflect.apply(original,f,[e]);
          assert.equal(yes,true,path);
          trace.push("caught");
          return yes;
        };
      }});
    } else {
      const subject=new Proxy(fn,{
        get(f,k,r) {
          const got=Reflect.get(f,k,r);
          if(k==="length" || k==="prototype") trace.push([k,got]);
          return got;
        },
        set(f,k,v,r) {
          const ok=Reflect.set(f,k,v,r);
          trace.push(["set",k,v,ok]);
          return ok;
        },
        deleteProperty(f,k) {
          const ok=Reflect.deleteProperty(f,k);
          trace.push(["delete",k,ok]);
          return ok;
        },
      });
      ctx[name]=subject;
      if(kind==="readonly") {
        track(ctx,"verifyNotWritable",(f,self,args)=>{
          assert.equal(args.length,4,path);
          assert.equal(args[0],subject,path);
          assert.deepEqual([...args].slice(1),["length",null,Infinity],path);
          trace.push("probe");
          return Reflect.apply(f,self,args);
        });
      }
      if(kind==="deletion") {
        track(ctx.Object.prototype,"hasOwnProperty",(f,self,args)=>{
          const yes=Reflect.apply(f,self,args);
          if(self===subject) {
            assert.deepEqual([...args],["length"],path);
            trace.push(["own",yes]);
          }
          return yes;
        });
      }
    }
  }
  return result=>{
    assert.equal(result,undefined,path);
    if(looping) {
      assert.equal(ctx.result,true,path);
      assert.ok(!Object.keys(kind==="globalLoop"?ctx:fn).includes(watched),path);
      assert.notEqual(ctx.p,watched,path);
    }
    if(kind==="readonly") assert.equal(ctx.x,1,path);
    if(kind==="deletion") {
      assert.equal(own(fn,"length"),undefined,path);
      assert.equal(fn.length,0,path);
    } else {
      assert.deepEqual(own(fn,"length"),fields.get("length"),path);
    }
    assert.deepEqual(own(ctx.Function.prototype,"length"),inherited,path);
    assert.deepEqual(own(fn,"name"),fields.get("name"),path);
    if(!instrument) {
      assert.deepEqual(own(ctx,name),binding,path);
      return;
    }
    const length=["length",1];
    const expected={
      arity:[length],prototype:[["prototype",undefined]],construction:["caught"],
      globalLoop:["hidden"],lengthLoop:["hidden"],
      deletion:[["own",true],["delete","length",true],["own",false],["length",0]],
      readonly:[length,"probe",length,["set","length",Infinity,false],length,length],
    }[kind];
    assert.equal(trace.length,spec.probes,path);
    assert.deepEqual(trace,expected,path);
  };
}
function track(holder,key,apply) {
  const d=Object.getOwnPropertyDescriptor(holder,key);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(holder,key,{...d,value:new Proxy(d.value,{apply})});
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

export const uriBinding = makeObserver(select(cases,core),monitor);
export const uriBindingProperty = makeObserver(select(cases,property),monitor);
