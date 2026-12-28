import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, scripts, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/function/S13.2.2_A1_T1.js",{"sha256":"673ad38ff9c3a0bbeec630d3d10927c3efe711ee7c35e50fc796cd2ad5326efa","profile":"ordinaryNew","kind":"inherit"}],
  ["test/language/statements/function/S13.2.2_A1_T2.js",{"sha256":"831736472eb25b08f4b9f0ca4bd4db6736f04528bb8145067d00fa89dcfb8bd6","profile":"ordinaryNew","kind":"inherit"}],
  ["test/language/statements/function/S13.2.2_A2.js",{"sha256":"3b3adcf1f2ad5ff9d65be2cbeb52031f5707e6ae51f8f3ad820d9cb4562d055e","profile":"ordinaryNew","kind":"noncallable"}],
  ["test/language/statements/function/S13.2.2_A3_T1.js",{"sha256":"879d1872089a75f973eff53b3028684f014f1708a33516b2239d494f1559a143","profile":"ordinaryNew","kind":"fallback"}],
  ["test/language/statements/function/S13.2.2_A3_T2.js",{"sha256":"225cdbf6e0d2c4ec4727e04980ba5db8890b48834467e6f4f007473f769e3f72","profile":"ordinaryNew","kind":"fallback"}],
  ["test/language/statements/function/S13.2.2_A4_T1.js",{"sha256":"044ff1fed0569e1957a8182746390e3785f0e364727a506ec0266fa0a7cd5716","profile":"ordinaryNew","kind":"method"}],
  ["test/language/statements/function/S13.2.2_A4_T2.js",{"sha256":"3915826d13be416e5bd3bd7e9fa7c926470d757a75d535541e9b205eacd6ea83","profile":"ordinaryNew","kind":"method"}],
  ["test/language/statements/function/S13.2_A1_T1.js",{"sha256":"da463f14e0ec1b0087b0002ce0f2d2b7dccfefd5e6d4d7f94c15fcfb459be239","profile":"ordinaryNew","kind":"created"}],
  ["test/language/statements/function/S13.2_A1_T2.js",{"sha256":"fb460c105411f9631d2d05bd1e96878c78b0d49e1bee8bed92b6265afc4b0232","profile":"ordinaryNew","kind":"created"}],
  ["test/language/statements/function/S13.2_A3.js",{"sha256":"da8027d4ffb9f8f2d0778dc3e711b5776fb2370b7478bd0b288e9596acf6fb01","profile":"ordinaryNew","kind":"arity"}],
  ["test/language/statements/function/S13.2_A4_T1.js",{"sha256":"b2c5647141a3db1286c1643784191acb3af96a50ab48d0317a57fabfada7e68d","profile":"ordinaryNew","kind":"metadata","target":"__func"}],
  ["test/language/statements/function/S13.2_A4_T2.js",{"sha256":"22106430cd8a5fcdd2766cbab1361d228d6d3896815e50edc1f1197ad8475378","profile":"ordinaryNew","kind":"metadata","target":"__gunc"}],
  ["test/language/statements/function/S13.2_A5.js",{"sha256":"b27d77cf9068d9c8cb307c08e5bf09e9f6b843c2e41f27f612a9ed98024a296b","profile":"ordinaryNew","kind":"lineage"}],
  ["test/language/statements/function/13.2-17-1.js",{"sha256":"b73e1ba7200ebb761777257645d7b135f7a38aadb7c63b63305aef0371296eab","profile":"ordinaryNewProperty","kind":"constructor"}],
  ["test/language/statements/function/13.2-18-1.js",{"sha256":"e6bafd2044995671a5a73820980a62b2c5973f55338cf28b53980dd5419c1d12","profile":"ordinaryNewProperty","kind":"prototype"}],
]);


const helpers = new Map([...scripts,["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"]]);
const profiles = new Map([
  ["ordinaryNewProperty",{flags:[],modes:["sloppy","strict"],includes:["propertyHelper.js"]}]
]);
export const { verifyEval, trace } = pinned(cases,profiles,helpers);

function ordinary(path,f,name,arity,fnProto) {
  assert.equal(typeof f,"function",path);
  assert.equal(Object.getPrototypeOf(f),fnProto,path);
  expectData(path,f,"name",name,false,false,true);
  expectData(path,f,"length",arity,false,false,true);
  expectData(path,f,"prototype",f.prototype,true,false,false);
}

function basic(ctx,{path},mode,spec) {
  const objectProto = ctx.Object.prototype;
  const fnProto = ctx.Function.prototype;
  const clean = noFailure(ctx,path);
  const complete = sameChecks(ctx,path,[]);
  function named(name,n = 0) {
    const f = ctx[name];
    ordinary(path,f,name,n,fnProto);
    return f;
  }
  function paired(name,n = 0) {
    const f = named(name,n);
    assert.equal(Object.getPrototypeOf(f.prototype),objectProto,path);
    expectData(path,f.prototype,"constructor",f,true,false,true);
    return f;
  }
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    switch (spec.kind) {
      case "created":
        paired("__func");
        break;
      case "metadata":
        paired(spec.target);
        assert.equal(Object.hasOwn(ctx,"__prop"),false,path);
        expectData(path,ctx,"__constructor_was__enumed",undefined,true,true,false);
        break;
      case "lineage":
      case "arity":
        assert.notEqual(paired("__func"),paired("__gunc",spec.kind === "arity" ? 3 : 0),path);
        break;
      case "noncallable":
      case "inherit": {
        const rose = spec.kind === "noncallable";
        const parent = paired("__PROTO");
        const child = rose ? ctx.__rose : ctx.__monster;
        const type = rose ? "flower" : "monster";
        assert.equal(rose ? ctx.__ROSE : ctx.__PREDATOR,rose ? "rose" : "predator",path);
        assert.equal(rose ? ctx.__PLANT : ctx.__MONSTER,type,path);
        expectData(path,parent,"type",type,true,true,true);
        assert.equal(named("__FACTORY").prototype,parent,path);
        assert.equal(Object.getPrototypeOf(child),parent,path);
        assert.equal(typeof child,"object",path);
        assert.equal(Object.hasOwn(child,"type"),false,path);
        assert.equal(child.type,type,path);
        break;
      }
      case "fallback":
        assert.equal(named("__FACTORY").prototype,1,path);
        assert.equal(Object.getPrototypeOf(ctx.__device),objectProto,path);
        break;
      case "method": {
        const p = named("__FACTORY").prototype;
        assert.equal(ctx.__CUBE,"cube",path);
        assert.equal(Object.getPrototypeOf(p),objectProto,path);
        expectData(path,p,"shape","cube",true,true,true);
        expectData(path,p,"printShape",p.printShape,true,true,true);
        ordinary(path,p.printShape,"printShape",0,fnProto);
        assert.equal(Object.getPrototypeOf(ctx.__device),p,path);
        assert.equal(ctx.__device.printShape,p.printShape,path);
        assert.equal(ctx.__device.shape,"cube",path);
        assert.deepEqual(Reflect.ownKeys(ctx.__device),[],path);
        break;
      }
      default: assert.fail(path);
    }
  };
}

const label = "The desc argument should be an object or undefined, ";
const descriptor = ["object","object",label + "[object Object]"];

// Additional authenticated realm. The original execution keeps its
// unmodified descriptors. Count calls even if a getter has no visible effect.
function untouched(ctx,path,ctor) {
  const root = ctor ? ctx.Object.prototype : ctx.Function.prototype;
  const name = ctor ? "constructor" : "prototype";
  let installs = 0, reads = 0, writes = 0;
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,self,args) {
      assert.equal(args.length,3,path);
      const [owner,k,d] = args;
      assert.equal(owner,root,path);
      assert.equal(k,name,path);
      assert.equal(installs++,0,path);
      assert.equal(d.get,ctx.getFunc,path);
      assert.equal(d.set,ctx.setFunc,path);
      assert.equal(d.configurable,true,path);
      d.get = new Proxy(d.get,{apply(f,r,a) { reads++; return Reflect.apply(f,r,a); }});
      d.set = new Proxy(d.set,{apply(f,r,a) { writes++; return Reflect.apply(f,r,a); }});
      return Reflect.apply(fn,self,args);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(installs,1,path);
    assert.equal(reads,0,path);
    assert.equal(writes,0,path);
    assert.equal(ctx.data,"data",path);
  };
}

function property(ctx,row,mode,spec,source) {
  const { path } = row;
  const ctor = spec.kind === "constructor";
  const objectProto = ctx.Object.prototype, fnProto = ctx.Function.prototype;
  const owner = ctor ? objectProto : fnProto;
  const name = ctor ? "constructor" : "prototype";
  const clean = noFailure(ctx,path);
  const complete = sameChecks(ctx,path,ctor ?
    [["function","function"],descriptor,["data","data","data"]] :
    [["[object Object]","[object Object]"],descriptor,["data","data"]]);
  let probes = 0, neg = 0, fields;
  function interception() {
    const desc = Object.getOwnPropertyDescriptor(owner,name);
    assert.equal(desc.get,ctx.getFunc,path);
    assert.equal(desc.set,ctx.setFunc,path);
    assert.equal(desc.configurable,true,path);
    assert.equal(desc.enumerable,false,path);
  }
  ctx.assert.notSameValue = new Proxy(ctx.assert.notSameValue,{
    apply(fn,self,args) {
      if (neg++ === 0 && !ctor) {
        assert.equal(probes,0,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],ctx.fun.prototype,path);
        assert.equal(args[1],100,path);
      } else {
        assert.equal(probes,1,path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],fields,path);
        assert.equal(args[1],null,path);
        assert.equal(args[2],label + "null",path);
      }
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.verifyProperty = new Proxy(ctx.verifyProperty,{
    apply(fn,self,args) {
      assert.equal(probes++,0,path);
      assert.equal(args.length,3,path);
      const [obj,k,d] = args;
      fields = d;
      assert.equal(obj,ctor ? ctx.fun.prototype : ctx.fun,path);
      assert.equal(k,name,path);
      interception();
      ordinary(path,ctx.fun,"fun",0,fnProto);
      const p = ctx.fun.prototype;
      assert.equal(Object.getPrototypeOf(p),objectProto,path);
      expectData(path,p,"constructor",ctx.fun,true,false,true);
      assert.equal(Object.getPrototypeOf(d),objectProto,path);
      assert.deepEqual(Reflect.ownKeys(d),["writable","enumerable","configurable"],path);
      expectData(path,d,"writable",true,true,true,true);
      expectData(path,d,"enumerable",false,true,true,true);
      expectData(path,d,"configurable",ctor,true,true,true);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,true,path);
      interception();
      if (ctor) assert.equal(Object.hasOwn(p,k),false,path);
      else expectData(path,obj,k,p,true,false,false);
      return out;
    }
  });
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    assert.equal(probes,1,path);
    assert.equal(neg,ctor ? 1 : 2,path);
    assert.equal(ctx.data,"data",path);
    if (ctor) {
      interception();
      assert.equal(ctx.desc.value,ctx.Object,path);
      assert.equal(ctx.desc.writable,true,path);
      assert.equal(ctx.desc.enumerable,false,path);
      assert.equal(ctx.desc.configurable,true,path);
    } else assert.equal(Object.hasOwn(owner,name),false,path);
    trace(row,mode,spec,source,realm => untouched(realm,path,ctor));
  };
}
export const ordinaryNew = makeObserver(select(cases,"ordinaryNew"),basic);
export const ordinaryNewProperty = makeObserver(select(cases,"ordinaryNewProperty"),property);
