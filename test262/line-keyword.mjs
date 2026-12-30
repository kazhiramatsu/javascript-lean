import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned, scripts } from "./function-checked.mjs";
import { bindings, instrument, makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/async-arrow-function/async-lineterminator-identifier-throws.js",{"sha256":"6ce06caba5b72d878734023a1610c9f843aa4ed7c4a982a59a1beec06bc55849","kind":"arrow","probes":1,"profile":"lineKeyword"}],
  ["test/language/expressions/async-arrow-function/escaped-async-line-terminator.js",{"sha256":"e6809c4fae6e6083363f13ade87e7a84166c6fd98d61af49d7e8363a268a0e9b","kind":"escaped","probes":1,"profile":"lineKeyword"}],
  ["test/language/expressions/async-arrow-function/prototype.js",{"sha256":"c5c6a130be9b96181a8961d4304f8c349b9682f0472a11fc2bf69712ad66183e","kind":"intrinsic","probes":1,"profile":"lineKeywordIntrinsic","dynamic":true}],
  ["test/language/expressions/async-function/syntax-expression-is-PrimaryExpression.js",{"sha256":"2492bbcd1dff3cfd673d51688b486920ae82e7b17a0c0d2afb3b1105a74d9d42","kind":"expression","probes":1,"profile":"lineKeyword"}],
  ["test/language/statements/async-function/syntax-declaration-line-terminators-allowed.js",{"sha256":"eb1aba7cdffc80dd0ffe35eb4f7e195a48f05c2bf0db65562cef826c344e64fb","kind":"declaration","probes":1,"profile":"lineKeyword"}],
  ["test/language/statements/async-function/syntax-declaration-no-line-terminator.js",{"sha256":"aaa026d9dae3a49b41da76ba7f3b74607f7d104cf56fd3684e7613134d095869","kind":"split","probes":1,"profile":"lineKeyword"}],
]);

const select = profile=>new Map([...cases].filter(([,s])=>s.profile === profile));
const intrinsic = select("lineKeywordIntrinsic");
const wellKnown = "wellKnownIntrinsicObjects.js";
const profiles = new Map([["lineKeywordIntrinsic",
  {flags:[],modes:["sloppy","strict"],includes:[wellKnown]}]]);
const controls = pinned(intrinsic,profiles,new Map([
  ...scripts,[wellKnown,"bf52f7cca33e62937a9f800b67f6c9d4e4a0bc5819115223f6782f8cb84536a4"]
]));
export const { permitsEval, verifyEval, requireSource } = controls;

// Never call a submitted function or compile submitted strings here.
function asyncPrototype(ctx) {
  return new Script("Object.getPrototypeOf(async function(){})").runInContext(ctx,{timeout:1000});
}

function shape(path,fn,name,proto) {
  assert.equal(typeof fn,"function",path);
  assert.equal(fn.name,name,path);
  assert.equal(fn.length,0,path);
  assert.equal(Object.getPrototypeOf(fn),proto,path);
  assert.equal(Object.hasOwn(fn,"prototype"),false,path);
}

function checkExpression(row,mode,spec,source) {
  const {path} = row;
  let proto;
  let installed = false;
  try {
    instrument(row,mode,spec,source,ctx=>{
      proto = asyncPrototype(ctx);
      assert.equal("prototype" in proto,false,path);
      let reads = 0;
      Object.defineProperty(proto,"prototype",{configurable:true,get(){
        reads++;
        shape(path,this,"foo",proto);
        return undefined;
      }});
      installed = true;
      return result=>{
        assert.equal(result,undefined,path);
        assert.equal("foo" in ctx,false,path);
        assert.equal(reads,1,path);
      };
    });
  } finally {
    if (installed) assert.ok(Reflect.deleteProperty(proto,"prototype"),path);
  }
}

function catchReference(ctx,path) {
  const Ref = ctx.ReferenceError;
  let tests = 0, entered = 0, failed = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      tests++;
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],Ref,path);
      assert.equal(typeof args[1],"function",path);
      const callback = new Proxy(args[1],{
        apply(body,receiver,inputs) {
          entered++;
          assert.equal(inputs.length,0,path);
          try {
            return Reflect.apply(body,receiver,inputs);
          } catch (err) {
            assert.equal(Object.getPrototypeOf(err),Ref.prototype,path);
            assert.equal(err.constructor,Ref,path);
            failed++;
            throw err;
          }
        }
      });
      const result = Reflect.apply(fn,self,[Ref,callback]);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return ()=>{
    assert.deepEqual([tests,entered,failed],[1,1,1],path);
    assert.equal("foo" in ctx,false,path);
    assert.equal("async" in ctx,false,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  assert.equal("foo" in ctx,false,path);
  assert.equal("async" in ctx,false,path);
  const base = asyncPrototype(ctx);
  assert.equal(Object.getPrototypeOf(base),ctx.Function.prototype,path);
  assert.equal("prototype" in base,false,path);
  if (spec.kind === "expression") {
    return result=>{
      assert.equal(result,undefined,path);
      assert.equal("foo" in ctx,false,path);
      checkExpression(row,mode,spec,source);
    };
  }
  if (spec.kind === "declaration") {
    let calls = 0;
    ctx.assert = new Proxy(ctx.assert,{
      apply(fn,self,args) {
        calls++;
        assert.equal(args.length,1,path);
        assert.equal(args[0],true,path);
        return Reflect.apply(fn,self,args);
      }
    });
    return result=>{
      assert.equal(result,undefined,path);
      assert.equal(calls,1,path);
      shape(path,ctx.foo,"foo",base);
      bindings(ctx,path,["foo"],new Map([["foo",ctx.foo]]));
    };
  }
  const done = catchReference(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    done();
  };
}

function helperMonitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),path);
  const base = asyncPrototype(ctx);
  const expected = base.constructor;
  assert.equal("AsyncFunction" in ctx,false,path);
  assert.equal(expected.prototype,base,path);
  assert.equal(Object.getPrototypeOf(base),ctx.Function.prototype,path);
  const done = sameChecks(ctx,path,[[base,base]]);
  const events = [];
  ctx.getWellKnownIntrinsicObject = new Proxy(ctx.getWellKnownIntrinsicObject,{
    apply(fn,self,args) {
      assert.equal(args.length,1,path);
      assert.equal(args[0],"%AsyncFunction%",path);
      const bound = Reflect.apply(fn,self,args);
      assert.equal(bound,expected,path);
      events.push("intrinsic");
      return bound;
    }
  });
  ctx.Object.getPrototypeOf = new Proxy(ctx.Object.getPrototypeOf,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      shape(path,args[0],"",base);
      assert.equal(ctx.AsyncFunction,expected,path);
      const proto = Reflect.apply(fn,self,args);
      assert.equal(proto,base,path);
      events.push("arrow");
      return proto;
    }
  });
  return result=>{
    assert.equal(result,undefined,path);
    done();
    assert.deepEqual(events,["intrinsic","arrow"],path);
    bindings(ctx,path,["AsyncFunction"],new Map([["AsyncFunction",expected]]));
  };
}

export const lineKeyword = makeObserver(select("lineKeyword"),monitor);
export const lineKeywordIntrinsic = makeObserver(intrinsic,helperMonitor);
