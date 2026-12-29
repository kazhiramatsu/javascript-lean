// Observe only the second realm.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { watchUsingTrials } from "./using-throw.mjs";

const scripts = new Map([
  ["test/language/statements/await-using/fn-name-arrow.js",["246944afdbd353a599d1a1ff3f859a3a0a72f1ca4b2a94c5006a25978b9cd25f",true,"arrow"]],
  ["test/language/statements/await-using/fn-name-class.js",["0f2f241fdf6a27bdefa54d68ac8db5da2d7faa00e561c1f38bca5e558e510e15",true,"cls"]],
  ["test/language/statements/await-using/fn-name-cover.js",["82ed82ceaf40617fbb98f9ac7178ebdb89c7fdee1f5ab60d6c2cf8380a80e233",true,"cover"]],
  ["test/language/statements/await-using/fn-name-fn.js",["b8250017ce35d29943c2cf285510f646981e737e67ffe19b4757c62283cc6abd",true,"fn"]],
  ["test/language/statements/await-using/fn-name-gen.js",["32279e9584691cb7b0cc01076a508d0e22289e4d8e84f14847aaf4ca699b725b",true,"gen"]],
  ["test/language/statements/using/fn-name-arrow.js",["07050b0cc636180c4fe55aa43459390d55e116188d2c4876ab0d1d79a27e6071",false,"arrow"]],
  ["test/language/statements/using/fn-name-class.js",["3b9dbc06a8076cd81722ef114bc020d442be1ea0344b3dbe8b2085aa73134168",false,"cls"]],
  ["test/language/statements/using/fn-name-cover.js",["47cf5b46045d125eeafcfcc36c40dc54fe39cedd3720206c39546fc09266191f",false,"cover"]],
  ["test/language/statements/using/fn-name-fn.js",["170b28dbeee8ac8335c420baa9ed89bbc4340f43c7366e831685fea63e505a35",false,"fn"]],
  ["test/language/statements/using/fn-name-gen.js",["b4b090032521f0920a708bf3d35f8f6c9d9970be38de27e45516ba81263d7ab4",false,"gen"]],
]);

export function usingNameSite(path) {
  const spec = scripts.get(path);
  if (spec) return spec[1] ? "usingNameAsync" : "usingName";
}

export function usingNameMetadata(row,profile) {
  assert.equal(usingNameSite(row.path),profile,row.path);
  assert.ok(scripts.has(row.path),row.path);
  const [digest,async,form] = scripts.get(row.path);
  assert.equal(row.sha256,digest,row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.features],
    ["positive",null,["sloppy","strict"],
      form === "cls" ? ["class","explicit-resource-management"] :
      form === "gen" ? ["generators","explicit-resource-management"] :
        ["explicit-resource-management"]],row.path);
  assert.deepEqual(row.flags,async ? ["async"] : [],row.path);
  assert.deepEqual(row.includes,async ? ["propertyHelper.js","asyncHelpers.js"] : ["propertyHelper.js"],row.path);
  assert.deepEqual(row.harness,async ? ["assert.js","sta.js","doneprintHandle.js","propertyHelper.js","asyncHelpers.js"] :
    ["assert.js","sta.js","propertyHelper.js"],row.path);
  return true;
}


const generator = new Script("Object.getPrototypeOf(function*(){})",
  {filename:"using-name-intrinsics.js"});

function descriptor(path,obj,key,value,writable,enumerable) {
  const d = Object.getOwnPropertyDescriptor(obj,key);
  assert.ok(d,path);
  assert.equal(d.value,value,path);
  assert.deepEqual([d.writable,d.enumerable,d.configurable],[writable,enumerable,true],path);
}

export function monitorUsingName(ctx,path,profile) {
  assert.equal(usingNameSite(path),profile,path);
  const [,async,form] = scripts.get(path);
  const {watch,realm,log} = watchUsingTrials(ctx,path,async);
  const proto = form === "gen" ? generator.runInContext(ctx,{timeout:1000}) : realm.fn;
  const own = form === "cls";
  const helperNames = ["verifyNotEnumerable","verifyNotWritable","verifyConfigurable"];
  const calls = [], negatives = [];
  let probing = false, target;
  assert.equal(Object.hasOwn(realm.fn,realm.dispose),false,path);
  if (!own && async) {
    // Intercept after the real prototype assignment and before capture.
    watch(ctx,"asyncTest",(fn,self,args)=>{
      watch(realm.fn,realm.dispose,(method,receiver,params)=>{
        log.push("dispose");
        assert.equal(params.length,0,path);
        assert.equal(Object.getPrototypeOf(receiver),proto,path);
        calls.push(receiver);
        return Reflect.apply(method,receiver,params);
      });
      return Reflect.apply(fn,self,args);
    });
  }
  watch(ctx,"assert",(fn,self,args)=>{
    if (!probing) {
      log.push("different");
      assert.equal(args.length,1,path);
      assert.equal(args[0],true,path);
    }
    return Reflect.apply(fn,self,args);
  });
  if (own) watch(ctx.assert,"notSameValue",(fn,self,args)=>{
    negatives.push(args);
    log.push("different");
    return Reflect.apply(fn,self,args);
  });
  watch(ctx.assert,"sameValue",(fn,self,args)=>{
    if (!probing) {
      assert.deepEqual([...args],[form,form],path);
      log.push("same");
    }
    return Reflect.apply(fn,self,args);
  });
  for (const label of helperNames) watch(ctx,label,(fn,self,args)=>{
    const [obj,name] = args;
    assert.equal(args.length,2,path);
    assert.equal(name,"name",path);
    if (!target) target = obj;
    assert.equal(target,obj,path);
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    descriptor(path,obj,name,form,false,false);
    const method = own && async ? realm.asyncDispose : realm.dispose;
    const owner = own ? obj : realm.fn;
    const fnValue = obj[method];
    assert.equal(typeof fnValue,"function",path);
    assert.equal(Object.hasOwn(obj,method),own,path);
    descriptor(path,owner,method,fnValue,true,!own);
    if (!own && async) assert.equal(obj[realm.asyncDispose],undefined,path);
    log.push(label);
    probing = true;
    let result;
    try { result = Reflect.apply(fn,self,args); }
    finally { probing = false; }
    assert.equal(result,undefined,path);
    if (label === "verifyConfigurable") assert.equal(Object.hasOwn(obj,name),false,path);
    else descriptor(path,obj,name,form,false,false);
    return result;
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(Object.hasOwn(target,"name"),false,path);
    const expected = async ? ["begin"] : [];
    if (form !== "arrow") expected.push("different");
    if (own) {
      expected.push("different");
      assert.equal(negatives.length,2,path);
      assert.deepEqual([...negatives[0]],["x","xCls"],path);
      assert.equal(typeof negatives[1][0],"function",path);
      assert.equal(negatives[1][0].name,"name",path);
      assert.equal(negatives[1][1],"xCls2",path);
    }
    expected.push("same",...helperNames);
    if (!own && async) {
      assert.equal(calls[0],target,path);
      expected.push("dispose");
    }
    if (async) expected.push("returned");
    if (!own && async && form !== "arrow") {
      assert.notEqual(calls[1],target,path);
      assert.equal(calls[1].name,form === "cover" ? "" : "x",path);
      expected.push("dispose");
    }
    if (async) expected.push("done");
    assert.deepEqual(log,expected,path);
  };
}
