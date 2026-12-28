import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/statements/function/S13_A11_T1.js",{"sha256":"a4dd3a02a49fca4adc443d5e9e9da0dcd4b7883186d22decec2d7a5f484f167d","kind":"binding","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/S13_A11_T2.js",{"sha256":"0c11a326a12bfa22f4650bf484a6eb9adb91959c505583e9b22596c4b141b337","kind":"typeofBinding","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/S13_A11_T3.js",{"sha256":"7abf71c816667889e6af88798b1b24804cfdb26cee36ba71baaebba8982f8ab6","kind":"first","profile":"ordinaryArguments"}],
  ["test/language/statements/function/S13_A11_T4.js",{"sha256":"063988732608de25baa3cfabe31ab3bbc4a60e7747face9f79055c00e61b5738","kind":"all","profile":"ordinaryArguments"}],
  ["test/language/statements/function/S13_A13_T1.js",{"sha256":"3347cf8a33b53ede59a2ca752d987233cd238d1ee38af4d989140f7dae254cba","kind":"delete","profile":"ordinaryArguments"}],
  ["test/language/statements/function/S13_A13_T2.js",{"sha256":"c3a17760a7dc5941b1a3af3b681a77caf2a7c456ad978649800199b439685616","kind":"changed","profile":"ordinaryArguments"}],
  ["test/language/statements/function/S13_A13_T3.js",{"sha256":"6525552369326c731e4233864d82666f5779c2fbb24f9f8e6e02c64dcb93594c","kind":"recreate","profile":"ordinaryArguments"}],
  ["test/language/statements/function/S13_A15_T1.js",{"sha256":"5d1e6a27cf95a7043330a2ff7612471be3ea17b24c9695e694be92050572ff88","kind":"formal","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/S13_A15_T2.js",{"sha256":"adcd2f020c80006174af35e9cdaff62a9fd1036ec2f72e839de23153d794dd6a","kind":"override","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/S13_A15_T3.js",{"sha256":"124de2e96d8ca65868c40aefdbb58e21004d2af378a491e3a1efb251d5ced1b8","kind":"empty","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/S13_A15_T4.js",{"sha256":"969d7afad01f1dce6baf7502b412c0f724464d5f8091049f9e7ceb1b68a41f5a","kind":"early","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/S13_A15_T5.js",{"sha256":"8d01dd29ad9429ee6ccbfb6627379bd9c2c09ec8e423c4a266b06e3bf1469288","kind":"outer","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/S13_A8_T1.js",{"sha256":"3f7ae5607c35c4098f5e8997bcca0507192e4115b109bff34ff76fb467173da3","kind":"three","profile":"ordinaryArguments"}],
  ["test/language/statements/function/S13_A8_T2.js",{"sha256":"9b3e2664eb0d87f9d1c4e66540dca0261f1e2c1136d90253b67d3c3767f07843","kind":"none","profile":"ordinaryArguments"}],
  ["test/language/statements/function/arguments-with-arguments-fn.js",{"sha256":"2427212ff2c9417132c9b6580965068db70aa1e2466e9d6adec8e753d8815ee1","kind":"defaultFunction","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/arguments-with-arguments-lex.js",{"sha256":"83eae2c58e62858b5b39714d1177a1c57ea0d0cffff7f4550e11ae8da39370ec","kind":"defaultLexical","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/line-terminator.js",{"sha256":"c7c9f8e2c95f549c0c47f89ecd57f4eeebd2c1a742b9aaf50875aa3a377d19e6","kind":"spacing","profile":"ordinaryArguments"}],
  ["test/language/statements/function/name-arguments-non-strict.js",{"sha256":"97cb808bc781d734147cc45caee88b41f3047b27aa1947445dfb244b839ca09d","kind":"arguments","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/name-eval-non-strict.js",{"sha256":"281afdfe29e96bc7b4d568b463b7e5d5f427909f71732ef9fc1eec217817d692","kind":"eval","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/param-arguments-non-strict.js",{"sha256":"b1d10536b5983a10cea106073a507d66d95987e1a878fe53869431b51b1fbbed","kind":"argumentsParam","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/param-duplicated-non-strict.js",{"sha256":"0fd0d248e7ae8517f33f1fb929973e612f86c7179a7a4dc400de16398cbbada2","kind":"duplicate","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/param-duplicated-trailing-comma-non-strict.js",{"sha256":"3498d366f74141c5d753dea715b0a29fbf2ed8fb28e3d5709b020d52d7ca2779","kind":"comma","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/param-eval-non-strict-is-correct-value.js",{"sha256":"5d6884c166def82856f473f9f48b5bf95ea4caad1abffb40ef765b92a33d6a1b","kind":"call","profile":"ordinaryArgumentsSloppy"}],
  ["test/language/statements/function/param-eval-non-strict.js",{"sha256":"3373db68c02f8f5bce1c7d74f171f033832f8a54e2a3da987735ba8f23824e09","kind":"evalParam","profile":"ordinaryArgumentsSloppy"}],
]);


const profiles = new Map([
  ["ordinaryArguments",{flags:[],modes:["sloppy","strict"]}],
  ["ordinaryArgumentsSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
const {verifyEval,requireSource} = pinned(cases,profiles);
export {verifyEval};

function evalAssertions(ctx,path,root) {
  let count = 0;
  let saved;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(target,receiver,args) {
      assert.equal(receiver,ctx.assert,path);
      assert.equal(args.length,2,path);
      if (count === 0) {
        assert.equal(typeof args[0],"object",path);
        assert.equal(Object.getPrototypeOf(args[0]),root,path);
        assert.equal(args[0],args[1],path);
        saved = args[0];
      } else {
        assert.equal(count,1,path);
        assert.equal(args[0],1,path);
        assert.equal(args[1],1,path);
      }
      count++;
      const result = Reflect.apply(target,receiver,args);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return () => {
    assert.equal(count,2,path);
    const value = new Script("evalValue").runInContext(ctx,{timeout:1000});
    const n = new Script("exprCallCount").runInContext(ctx,{timeout:1000});
    assert.equal(value,saved,path);
    assert.equal(n,1,path);
    assert.equal(Object.hasOwn(ctx,"evalValue"),false,path);
    assert.equal(Object.hasOwn(ctx,"exprCallCount"),false,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row, k = spec.kind;
  // Initialize the lazy iterator intrinsic in the realm of the Script.
  // A first read through the host context can materialize a different values function.
  const {root,proto,originalEval,iterator,key} = new Script(`({
    root:Object.prototype, proto:Function.prototype, originalEval:eval,
    iterator:Array.prototype.values, key:Symbol.iterator
  })`).runInContext(ctx,{timeout:1000});
  assert.equal(key,Symbol.iterator,path);
  assert.equal(Object.getPrototypeOf(iterator),proto,path);
  const clean = noFailure(ctx,path);
  const captures = k === "defaultFunction" || k === "defaultLexical";
  const checks = k === "call" ? evalAssertions(ctx,path,root) :
    sameChecks(ctx,path,captures ? [["object","object"],[0,0]] : []);
  const fn = (name,n) => {
    const f = ctx[name];
    expectData(path,ctx,name,f,true,true,false);
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),proto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",n,false,false,true);
    expectData(path,f,"prototype",f.prototype,true,false,false);
    assert.equal(Object.getPrototypeOf(f.prototype),root,path);
    expectData(path,f.prototype,"constructor",f,true,false,true);
    return f;
  };
  return result => {
    clean();
    checks();
    assert.equal(result,undefined,path);
    if (k === "eval") assert.notEqual(fn("eval",0),originalEval,path);
    else assert.equal(ctx.eval,originalEval,path);
    if (k === "arguments") fn("arguments",0);
    else if (k === "empty" || k === "outer") {
      expectData(path,ctx,"arguments",ctx.THE_ANSWER,true,true,false);
    } else {
      assert.equal("arguments" in ctx,false,path);
    }
    if (["override","empty","early","outer"].includes(k)) {
      expectData(path,ctx,"THE_ANSWER","Answer to Life, the Universe, and Everything",true,true,true);
    }
    switch (k) {
      case "binding": case "typeofBinding": case "first": case "all":
      case "override": case "early": case "outer": case "none":
        fn("__func",0);
        break;
      case "delete": case "changed": case "recreate": case "formal": case "empty":
        fn("__func",1);
        break;
      case "three": fn("__func",3); break;
      case "defaultFunction": case "defaultLexical": {
        fn("f",0);
        // V8 can resolve the iterator to the observing realm's values function.
        // Read both intrinsic descriptors in the realm running the Script.
        const {a,descriptor,d} = new Script(`({
          a:args, descriptor:Object.getOwnPropertyDescriptor(args,Symbol.iterator),
          d:Object.getOwnPropertyDescriptor(args,"callee")
        })`).runInContext(ctx,{timeout:1000});
        assert.deepEqual({...descriptor},
          {value:iterator,writable:true,enumerable:false,configurable:true},path);
        expectData(path,ctx,"args",a,true,true,false);
        assert.equal(Object.getPrototypeOf(a),root,path);
        expectData(path,a,"length",0,true,false,true);
        assert.ok(d && !d.enumerable && !d.configurable,path);
        assert.equal(Object.getPrototypeOf(d.get),proto,path);
        assert.equal(typeof d.get,"function",path);
        assert.equal(d.get,d.set,path);
        assert.equal(Reflect.ownKeys(a).length,3,path);
        break;
      }
      case "spacing": {
        const functions = ["x","y","z","w"].map(name => fn(name,0));
        assert.equal(new Set(functions).size,4,path);
        break;
      }
      case "arguments": case "eval": break;
      case "duplicate": case "comma": fn("foo",2); break;
      case "argumentsParam": case "evalParam": case "call": fn("foo",1); break;
      default: assert.fail(path);
    }
  };
}

export const ordinaryArguments = makeObserver(select(cases,"ordinaryArguments"),monitor);
export const ordinaryArgumentsSloppy = makeObserver(select(cases,"ordinaryArgumentsSloppy"),monitor);
