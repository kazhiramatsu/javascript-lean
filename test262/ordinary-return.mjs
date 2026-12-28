import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/function/S13.2.2_A10.js",{"sha256":"ef7833d953aca8cc1f13c0b0482d225667e61e69767b5f8dcc763911e4d1de18","kind":"assigned","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A11.js",{"sha256":"7fb0691172ee8f9df49d0b5ac821c03dd0cd8bb8a87d7f545f6d24f9f85806f9","kind":"receiver","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A12.js",{"sha256":"475b0d1fdf012869b03874195d58e24f098f1814dab7e45f339fa2193dfd6af4","kind":"local","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A13.js",{"sha256":"2483c29d6fc8d0c4ebba5a0ba19578c7018a6ca4bb0723a377d0e5885398f790","kind":"beforeEval","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A14.js",{"sha256":"430f5fa5fdcbc69f280bdd32846e7160ee62543357c5ac9482a665e97ef8e88d","kind":"direct","profile":"ordinaryReturnSloppy","dynamic":true}],
  ["test/language/statements/function/S13.2.2_A5_T1.js",{"sha256":"789962dc33d242425258f08f1ec354cdddaa1466a3f5e692bab7c3ce8745c67e","kind":"fields","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A5_T2.js",{"sha256":"e6d3b88052b662109e53704aa2c7af8b29d210745f1758db492254433b2c3a23","kind":"fields","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A6_T1.js",{"sha256":"987b7989708b38b8da73425cba67f9c5e146b85144bdcdee395012d60c1b7ab4","kind":"primitive","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A6_T2.js",{"sha256":"3ad2cc13f621ffdf8cd7bfa9eeb3939234d763530bc4c69d616c14ee34b46bc5","kind":"primitive","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A7_T1.js",{"sha256":"e6f6b826f3454f6b491f32bce7fe00bd3a2bcc459369b40c2b239ed7aebe9fc0","kind":"object","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A7_T2.js",{"sha256":"ac680acee04d1e01b5dc084b25d4646f439594c3fc8b9949883c3da550a72fac","kind":"object","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A8_T1.js",{"sha256":"32cd35909c0c38508262026c4b49726260c620ba68a0a152a9e9f29c1edf65ed","kind":"step","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A8_T2.js",{"sha256":"6a6ce45ec7562c11794fa023567024959b588bf7d8c08c4f4caa8d7c27a11ab7","kind":"append","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2.2_A8_T3.js",{"sha256":"b03c69a8cf22f03f4e3f7a92c6b17716f71f026ad7a67e31c2a34a9551bc4656","kind":"dynamic","profile":"ordinaryReturn","dynamic":true}],
  ["test/language/statements/function/S13.2.2_A9.js",{"sha256":"e5ae36dc5c2727f837e8abf2c1a09301a3ce53beee112fa9f40636f90ff6c506","kind":"missing","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2_A2_T1.js",{"sha256":"18cb83b3d5d5f2ed568dad3cd454caff1c9e570daf6eb6ff36400288ca831416","kind":"returned","profile":"ordinaryReturn","dynamic":false}],
  ["test/language/statements/function/S13.2_A2_T2.js",{"sha256":"7342ff3ac9a30db0bcc2cc37551616c7c5c910c205c4ae5b06b63e8f22d5d52a","kind":"captured","profile":"ordinaryReturn","dynamic":false}],
]);


const profiles = new Map([
  ["ordinaryReturn",{flags:[],modes:["sloppy","strict"]}],
  ["ordinaryReturnSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
const { permitsEval, verifyEval, requireSource, trace } = pinned(cases,profiles);
export { permitsEval, verifyEval };

const factory = new Set(["assigned","receiver","local","missing","beforeEval","direct"]);
const errors = new Set(["receiver","missing","beforeEval"]);
const escapes = new Set(["step","append","dynamic"]);

function finished(path,ctx,fnProto,objectProto,k) {
  const ordinary = (f,name,n) => {
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),fnProto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",n,false,false,true);
    expectData(path,f,"prototype",f.prototype,true,false,false);
    expectData(path,f.prototype,"constructor",f,true,false,true);
    assert.equal(Object.getPrototypeOf(f.prototype),objectProto,path);
  };
  const data = (obj,name,v) => expectData(path,obj,name,v,true,true,true);
  const global = (name,v) => expectData(path,ctx,name,v,true,true,false);
  if (factory.has(k)) {
    ordinary(ctx.FACTORY,"FACTORY",0);
    global("obj",errors.has(k) ? undefined : ctx.obj);
    assert.equal("func" in ctx,false,path);
    if (!errors.has(k)) {
      assert.equal(Object.getPrototypeOf(ctx.obj),ctx.FACTORY.prototype,path);
      data(ctx.obj,"id",k === "assigned" ? 5 : "id_string");
      if (k === "assigned") {
        data(ctx.obj,"func",ctx.obj.func);
        assert.equal(typeof ctx.obj.func,"function",path);
      } else assert.equal("func" in ctx.obj,false,path);
    }
  } else if (k === "fields") {
    ordinary(ctx.__FACTORY,"__FACTORY",2);
    const d = ctx.__device;
    assert.equal(Object.getPrototypeOf(d),ctx.__FACTORY.prototype,path);
    assert.deepEqual(Reflect.ownKeys(d),["volume","id","top"],path);
    data(d,"volume",8);
    data(d,"id",12342);
    data(d,"top",0.1);
    for (const [x,v] of [["color","red"],["bottom",1.1],["left",0.5]]) {
      assert.equal(x in d,false,path);
      global(x,v);
    }
  } else if (k === "primitive") {
    ordinary(ctx.__func,"__func",1);
    assert.equal(Object.getPrototypeOf(ctx.__obj),ctx.__func.prototype,path);
    data(ctx.__obj,"foo","fooValue");
    assert.equal("bar" in ctx.__obj,false,path);
  } else if (k === "object") {
    ordinary(ctx.__func,"__func",2);
    assert.equal(Object.getPrototypeOf(ctx.__obj__),objectProto,path);
    data(ctx.__obj__,"second","two");
    assert.equal("first" in ctx.__obj__,false,path);
    assert.equal("__obj" in ctx,false,path);
  } else if (escapes.has(k)) {
    ordinary(ctx.__func,"__func",2);
    ordinary(ctx.__instance,k === "dynamic" ? "anonymous" : "__gunc",1);
    data(ctx.__instance,"prop","two");
    assert.equal("first" in ctx.__instance,false,path);
    assert.equal("__gunc" in ctx,false,path);
  } else {
    assert.ok(k === "returned" || k === "captured",path);
    ordinary(ctx.__FUNC,"__FUNC",0);
    assert.equal("__GUNC" in ctx,false,path);
    assert.equal("__HUNC" in ctx,false,path);
    if (k === "returned") global("__JEDI","jedi");
    else global("__ROBOT","C3PO");
  }
}

// Observe a receiver that may become unreachable when the constructor
// returns a different object or throws. The hook converts the first write
// into an own data descriptor, then removes itself. Only the supplemental
// realm is instrumented.
function instrument(ctx,path,k) {
  const root = ctx.Object.prototype;
  const nativeEval = ctx.eval;
  const type = ctx.TypeError.prototype;
  const reference = ctx.ReferenceError.prototype;
  const hasInstance = ctx.Function.prototype[Symbol.hasInstance];
  const isFactory = factory.has(k);
  const key = isFactory ? "id" : k === "fields" ? "volume" : k === "primitive" ? "foo" : "first";
  const initial = isFactory ? 0 : k === "fields" ? 8 : k === "primitive" ? "fooValue" : "one";
  let count = 0, evalReads = 0, constructed = 0, caught = 0, receiver, fn;
  assert.equal(Object.hasOwn(root,key),false,path);
  Object.defineProperty(root,key,{
    configurable:true,
    set(value) {
      assert.equal(count++,0,path);
      assert.equal(value,initial,path);
      receiver = this;
      assert.equal(Reflect.deleteProperty(root,key),true,path);
      Object.defineProperty(this,key,{value,writable:true,enumerable:true,configurable:true});
    }
  });
  if (errors.has(k)) {
    Object.defineProperty(ctx.Test262Error,Symbol.hasInstance,{
      configurable:true,
      value(e) {
        assert.equal(caught++,0,path);
        assert.equal(Object.getPrototypeOf(e),k === "beforeEval" ? reference : type,path);
        const answer = Reflect.apply(hasInstance,this,[e]);
        assert.equal(answer,false,path);
        return answer;
      }
    });
  }
  if (k === "direct" || k === "beforeEval") {
    Object.defineProperty(ctx,"eval",{
      configurable:true,
      get() { evalReads++; return nativeEval; }
    });
  }
  if (k === "dynamic") {
    ctx.Function = new Proxy(ctx.Function,{
      apply(target,self,args) {
        assert.equal(constructed++,0,path);
        assert.equal(self,receiver,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],"arg",path);
        assert.equal(args[1],"return ++arg;",path);
        return fn = Reflect.apply(target,self,args);
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,1,path);
    assert.equal(caught,errors.has(k) ? 1 : 0,path);
    assert.equal(evalReads,k === "direct" ? 1 : 0,path);
    assert.equal(constructed,k === "dynamic" ? 1 : 0,path);
    if (k === "dynamic") assert.equal(fn,ctx.__instance,path);
    const target = isFactory ? ctx.FACTORY : k === "fields" ? ctx.__FACTORY : ctx.__func;
    assert.equal(Object.getPrototypeOf(receiver),target.prototype,path);
    if (isFactory) {
      if (errors.has(k)) {
        expectData(path,receiver,"id",0,true,true,true);
        assert.equal("func" in receiver,false,path);
        assert.equal(ctx.obj,undefined,path);
      } else assert.equal(receiver,ctx.obj,path);
    } else if (k === "fields") assert.equal(receiver,ctx.__device,path);
    else if (k === "primitive") assert.equal(receiver,ctx.__obj,path);
    else {
      expectData(path,receiver,"first","one",true,true,true);
      assert.notEqual(receiver,k === "object" ? ctx.__obj__ : ctx.__instance,path);
      assert.deepEqual(Reflect.ownKeys(receiver),["first"],path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const k = spec.kind;
  const objectProto = ctx.Object.prototype, fnProto = ctx.Function.prototype;
  const clean = noFailure(ctx,path);
  const complete = sameChecks(ctx,path,[]);
  return result => {
    clean();
    complete();
    assert.equal(result,undefined,path);
    finished(path,ctx,fnProto,objectProto,k);
    if (k !== "returned" && k !== "captured") {
      trace(row,mode,spec,source,realm => instrument(realm,path,k));
    }
  };
}
export const ordinaryReturn = makeObserver(select(cases,"ordinaryReturn"),monitor);
export const ordinaryReturnSloppy = makeObserver(select(cases,"ordinaryReturnSloppy"),monitor);
