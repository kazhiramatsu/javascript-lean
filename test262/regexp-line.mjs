// The unmodified Script runs first. Observe the caught error in an
// independent realm so that eval itself remains a direct intrinsic call.
import assert from "node:assert/strict";
import { pinned, scripts } from "./function-checked.mjs";

const prefix = "test/language/literals/regexp/";
const profiles = new Map(["regExpLine","regExpNameEval","regExpLineTable","regExpRangeEval"].map(p => [p,{flags:[],modes:["sloppy","strict"]}]));
const cases = new Map([
  ["7.8.5-1.js","a6be59e7fd42dc2a0120b6feac8da0e2591f6f8a4b248f41213ecaf607a8b8d9"],
  ["S7.8.5_A1.3_T2.js","dd3b70471bac6f4a9394eb0a40fd6fde9fc26092b9b896dead78e7fd3eca3371"],
  ["S7.8.5_A1.3_T4.js","b1aeb423feb6713d95e1fd6ca58a7340f0a3a37b48154c735c0eecac0fda13d4"],
  ["S7.8.5_A1.3_T5.js","d2821f3fa9de01e860dec5e9d7c39853e587baaee1282c75987f83bea5dc92eb"],
  ["S7.8.5_A1.3_T6.js","9ee65d856b659043eb6f69487a5716624bb7e16de91f3f771da97a7701e20339"],
  ["S7.8.5_A1.5_T2.js","041a59362cd045000c151f75265f611e5ba754a83aaa67e965688a6367df67b3"],
  ["S7.8.5_A1.5_T4.js","df812550aa0fdf7d02a0a1167026fa4ec1522bf628b62dfde2b6c814de0e17a0"],
  ["S7.8.5_A1.5_T5.js","ee7ff79ff0eaccc6f234fef57c240f570c7d0e383826b13aa2a18b7ae6bba981"],
  ["S7.8.5_A1.5_T6.js","ce5590ba72f7b4b95ee1ed7bb760944b166f6adae57d940fa342800df72358ee"],
  ["S7.8.5_A2.3_T2.js","184db7e0ffc74c569aa69a626a259a996ea6fe5cc033f05f3c1cee1d03bfa95b"],
  ["S7.8.5_A2.3_T4.js","a27901bd70394f22b7971aeb45b5c4ac08e558e9445acd72e49c6ee8301b7e0d"],
  ["S7.8.5_A2.3_T5.js","abb9d17ac402148dc109db33e4a4f4426a5c016e195b059f692bf022a848533b"],
  ["S7.8.5_A2.3_T6.js","f889fe2a683ac2e9d5597d4113f1e59d020e71cd11cf960fb6e2f6d9ed5b09d4"],
  ["S7.8.5_A2.5_T2.js","e21c74ffbbb70216c703fded54dd487382eb9ae957a44f2a195d877dbd269449"],
  ["S7.8.5_A2.5_T4.js","2ae8906d591cffaaff47d0bce0cd4ea4aceb8bd919b59efc4624c12a7b575e3b"],
  ["S7.8.5_A2.5_T5.js","519f96b0fd183b5fefee07b927562a2e7e8e796b2ff657ea029e3c947a708513"],
  ["S7.8.5_A2.5_T6.js","d324e3e0177fde19a2865877858cfdbfe94f7179beaab42d79b0dd3505a57312"],
].map(([file,sha256]) => [prefix+file,{
  sha256,profile:"regExpLine",dynamic:true,helper:file === "7.8.5-1.js"
}]));
cases.set(prefix+"named-groups/invalid-lone-surrogate-groupname.js",{
  sha256:"de193a558c653c4bad094ea68bcbaa38173bc4522481df5fc44982f3d912639d",
  profile:"regExpNameEval",dynamic:true,helper:true,errors:4
});
cases.set("test/staging/sm/RegExp/7.8.5-01.js",{
  sha256:"27405204de9ff6ee731c75ffffc913d2c7c9641bf1a5c99dde4a11b97425ff43",
  profile:"regExpLineTable",dynamic:true,helper:true,errors:11
});
cases.set("test/staging/sm/RegExp/unicode-class-range.js",{
  sha256:"2fd91c0d87da6fe41f7157f2380dc412efc3caced8120d26630d6842c788f4bf",
  profile:"regExpRangeEval",dynamic:true,helper:true,errors:18
});
const lines = pinned(cases,profiles);
const raw = new Map([
  ["unicode-class-raw.js","c363a47e1769b2515f9ad3cd49ca713616a57557979b707d2601410580d009e4",8,8,8],
  ["unicode-raw.js","711c1413713492c40ae099f23ce855b585c2e32100f00b1a60790360565a13e8",14,24,16],
].map(([file,sha256,constructs,arrays,nulls])=>["test/staging/sm/RegExp/"+file,
  {profile:"regExpRawUnits",dynamic:true,sha256,constructs,arrays,nulls}]));
for (const [file,sha256,constructs,arrays,nulls] of [
  ["unicode-class-lead-trail.js","bb87c4f3b94cd8723939dcb0ff2a5ccdf4a6f15ba9af937eed391e7264a789f9",6,37,8],
  ["unicode-lead-trail.js","cdce0caecbc1120dfcf0e1e9a5b306ded69d3d780c55d8ea05be943e4e105984",8,58,11],
]) raw.set("test/staging/sm/RegExp/"+file,
  {profile:"regExpUnitEscape",dynamic:true,helper:true,sha256,constructs,arrays,nulls,errors:12});

raw.set("test/staging/sm/RegExp/unicode-disallow-extended.js",{
  profile:"regExpUGrammar",dynamic:true,helper:true,constructs:0,arrays:23,nulls:0,errors:61,
  sha256:"c289ea5d7d85531c70344f28e12036dd6fad91bca692fe4813458a8d59c2c993",
});
const unitProfiles = new Map(["regExpRawUnits","regExpUnitEscape","regExpUGrammar"].map(p=>[p,{
  flags:[],modes:["sloppy","strict"],includes:["compareArray.js"]
}]));
const units = pinned(raw,unitProfiles,new Map([...scripts,["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"]]));

function observeUnits(ctx,spec,path) {
  const intrinsic = ctx.eval, C = ctx.RegExp, seen = new Set();
  const finishErrors = spec.errors ? observe(ctx,spec,path) : null;
  let constructs = 0, arrays = 0, nulls = 0, last;
  ctx.RegExp = new Proxy(C,{construct(target,args) {
    constructs++;
    return Reflect.construct(target,args);
  }});
  C.prototype.exec = new Proxy(C.prototype.exec,{apply(fn,self,args) {
    assert.equal(Object.getPrototypeOf(self),C.prototype,path);
    assert.ok(!seen.has(self),path);
    seen.add(self);
    assert.equal(self.lastIndex,0,path);
    assert.equal(last,undefined,path);
    last = Reflect.apply(fn,self,args);
    assert.equal(self.lastIndex,0,path);
    return last;
  }});
  for (const op of ["compareArray","sameValue"]) {
    ctx.assert[op] = new Proxy(ctx.assert[op],{apply(fn,self,args) {
      assert.equal(args[0],last,path);
      if (op==="compareArray") {
        assert.equal(Object.getPrototypeOf(last),ctx.Array.prototype,path);
        assert.notEqual(last,args[1],path);
        arrays++;
      } else {
        assert.equal(last,null,path);
        nulls++;
      }
      last = undefined;
      return Reflect.apply(fn,self,args);
    }});
  }
  return () => {
    assert.equal(ctx.eval,intrinsic,path);
    finishErrors?.();
    assert.equal(last,undefined,path);
    assert.deepEqual([constructs,arrays,nulls,seen.size],
      [spec.constructs,spec.arrays,spec.nulls,spec.arrays+spec.nulls],path);
  };
}

function observe(ctx,spec,path) {
  const caught = new Set();
  const intrinsic = ctx.eval;
  const SyntaxError = ctx.SyntaxError;
  function inspect(error) {
    assert.equal(Object.getPrototypeOf(error),SyntaxError.prototype,path);
    assert.equal(caught.has(error),false,path);
    caught.add(error);
  }
  if (spec.helper) {
    const original = ctx.assert.throws;
    ctx.assert.throws = (ctor,body,...rest) => {
      assert.equal(ctor,SyntaxError,path);
      return Reflect.apply(original,ctx.assert,[ctor,() => {
        try { return body(); }
        catch (error) { inspect(error); throw error; }
      },...rest]);
    };
  } else {
    const original = SyntaxError[Symbol.hasInstance];
    Object.defineProperty(SyntaxError,Symbol.hasInstance,{value(error) {
      inspect(error);
      return Reflect.apply(original,this,[error]);
    }});
  }
  return () => {
    assert.equal(ctx.eval,intrinsic,path);
    assert.equal(caught.size,spec.errors ?? 1,path);
  };
}

export function linePlan(row,profile,source,harness) {
  const matching = unitProfiles.has(profile);
  const {verifyEval,requireSource,trace} = matching ? units : lines;
  assert.equal(verifyEval(row,profile,harness),true,row.path);
  const spec = (matching ? raw : cases).get(row.path);
  requireSource(row,spec,source);
  return (ctx,mode) => {
    const intrinsic = ctx.eval;
    return () => {
      assert.equal(ctx.eval,intrinsic,row.path);
      trace(row,mode,spec,source,other => (matching ? observeUnits : observe)(other,spec,row.path));
    };
  };
}
