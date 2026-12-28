import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";
import { pinned, select } from "./function-checked.mjs";

// The pinned Node VM can reject eval even for non-strings when strings
// is disabled. dynamic grants the authenticated Script its VM capability.
// identity records the independent semantic obligation on each argument.
const cases = new Map([
  ["test/language/eval-code/direct/cptn-nrml-empty-block.js",{"sha256":"6053a291d193e40c7ffe005a0c6d97198ff1f088adebb15d2b9cdf1ab2d2ca1e","kind":"block","profile":"evalResult","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/direct/cptn-nrml-empty-do-while.js",{"sha256":"dfaa43cdffd2597b8531b49d39eece7ebaf9a98c9159f9fa8dc8da1643d947ab","kind":"once","profile":"evalResult","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/direct/cptn-nrml-empty-empty.js",{"sha256":"260038dc64f3f050b5ca08829783106d948a9b40299982275cedf0ea07faebbc","kind":"blank","profile":"evalResult","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/direct/cptn-nrml-empty-for.js",{"sha256":"c33556bc192a01cf0e06929b99d31de892a9e35137222c336dff4aff9fa47d62","kind":"for","profile":"evalResult","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/direct/cptn-nrml-empty-if.js",{"sha256":"ec0789ce11524b02bc4b9d729ad609c0504c7ecee6c4b1363e15dc16c33e11d4","kind":"branch","profile":"evalResult","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/direct/cptn-nrml-empty-switch.js",{"sha256":"306cfe84dd4c1bec1fe58d6906f3012e747b9164dfcd0cda2c504a979bcbc5e5","kind":"switch","profile":"evalResult","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/direct/cptn-nrml-empty-var.js",{"sha256":"d30f3026bccaaebe1d0870dda918c2a7ac34135972ef327a17d3857795fcffd9","kind":"variable","profile":"evalResult","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/direct/cptn-nrml-empty-while.js",{"sha256":"6e0f8c96d7421ac8c4d25ca4e3466a6ddce5fd0b9b7d0e178ae196dde51ef593","kind":"while","profile":"evalResult","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/direct/cptn-nrml-expr-obj.js",{"sha256":"522e80103c5c7b114612c90074a513921e7a7422c811539870c7e81feb49cc41","kind":"assign","profile":"evalResult","dynamic":true,"direct":true,"probes":2}],
  ["test/language/eval-code/direct/cptn-nrml-expr-prim.js",{"sha256":"f122676751f10137369144d5c35035a1b6a94856ca7f7af256bcd1094b16916e","kind":"primitive","profile":"evalResult","dynamic":true,"direct":true,"probes":4}],
  ["test/language/eval-code/direct/cptn-thrw-prim.js",{"sha256":"c27a03746751c2cabe8c30224716532a2522e6281f6dc84b191e2abe8452c889","kind":"throw","profile":"evalResult","dynamic":true,"direct":true,"probes":1}],
  ["test/language/eval-code/direct/non-string-object.js",{"sha256":"27c56f9e44f1f0e18077ab2c00f1153de4cc526c8194d5a4eb385afafec32617","kind":"wrapper","profile":"evalResult","dynamic":true,"identity":true,"direct":true,"probes":4}],
  ["test/language/eval-code/direct/non-string-primitive.js",{"sha256":"8702ef1546b04b57c3a5d5ffd6acbe4d498b1a307119f55432e289fc3e015854","kind":"identity","profile":"evalResult","dynamic":true,"identity":true,"direct":true,"probes":5}],
  ["test/language/eval-code/indirect/cptn-nrml-empty-block.js",{"sha256":"2d2146a7a36ba96fc5ec31f38a4ae1e2bbd5932ed77d1c5a2fa61c2270ae5467","kind":"block","profile":"evalResult","dynamic":true,"direct":false,"probes":1}],
  ["test/language/eval-code/indirect/cptn-nrml-empty-do-while.js",{"sha256":"f5dd27ec87c0107db1bfb2cf44b763a0ca5c712599c7dc9064fa13be750cde3d","kind":"once","profile":"evalResult","dynamic":true,"direct":false,"probes":1}],
  ["test/language/eval-code/indirect/cptn-nrml-empty-empty.js",{"sha256":"7d852db397e4f95c0d01e132e95710849035a85e826a39c3381f43cad6002246","kind":"blank","profile":"evalResult","dynamic":true,"direct":false,"probes":1}],
  ["test/language/eval-code/indirect/cptn-nrml-empty-for.js",{"sha256":"0560f59b0a6bdff39ec713c7188a560a55a7695adc198f03f792d6396824fb60","kind":"for","profile":"evalResult","dynamic":true,"direct":false,"probes":1}],
  ["test/language/eval-code/indirect/cptn-nrml-empty-if.js",{"sha256":"a482a660d59b1b3c4d458945e01f90cbbecfd4777b81279661cd5872abe55ae2","kind":"branch","profile":"evalResult","dynamic":true,"direct":false,"probes":1}],
  ["test/language/eval-code/indirect/cptn-nrml-empty-switch.js",{"sha256":"edd335c0c640a5d51b93a2d698c31c4a07a86a06e4cb897b05fb9acdc9ab7a75","kind":"switch","profile":"evalResult","dynamic":true,"direct":false,"probes":1}],
  ["test/language/eval-code/indirect/cptn-nrml-empty-var.js",{"sha256":"bd2f2799a4689c7da83f95fb2fcfab0e0f96154a9e095cd50165552fba0a6c79","kind":"variable","profile":"evalResult","dynamic":true,"direct":false,"probes":1}],
  ["test/language/eval-code/indirect/cptn-nrml-empty-while.js",{"sha256":"5fe25a0acba2e470dbbb7bc4d7af3aeb7903fdefa52c24c0929626d3eebc6dbf","kind":"while","profile":"evalResult","dynamic":true,"direct":false,"probes":1}],
  ["test/language/eval-code/indirect/cptn-nrml-expr-obj.js",{"sha256":"e274b2bb2092a56c6a59d785cb36d35053b690d69997602ddf965a6e28e2bfe9","kind":"assign","profile":"evalResult","dynamic":true,"direct":false,"probes":2}],
  ["test/language/eval-code/indirect/cptn-nrml-expr-prim.js",{"sha256":"39a15c0d4663f1a803116de4b6c15502a6b62bd2c9afda7fe2aebd096db79c0d","kind":"primitive","profile":"evalResult","dynamic":true,"direct":false,"probes":4}],
  ["test/language/eval-code/indirect/non-string-object.js",{"sha256":"fae0e989142eda68d56ffc645585767eb859459c9844963abdf22a28dd047d87","kind":"wrapper","profile":"evalResult","dynamic":true,"identity":true,"direct":false,"probes":4}],
  ["test/language/eval-code/indirect/non-string-primitive.js",{"sha256":"b8abdb7fd547170cf0849c98e955083a99db1a98fec2e4c3abf58c75e01ee400","kind":"identity","profile":"evalResult","dynamic":true,"identity":true,"direct":false,"probes":5}],
]);


const profiles = new Map([["evalResult",{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);
export {verifyEval};

function checker(ctx,path,spec) {
  const base = ctx.Object.prototype;
  const wrappers = [null,ctx.Number.prototype,ctx.Boolean.prototype,ctx.String.prototype];
  const unwrap = wrappers.map(x => x?.valueOf);
  const seen = [];
  function check(args) {
    const n = seen.length;
    assert.ok(n < spec.probes,path);
    if (spec.kind === "wrapper") {
      const x = args[0];
      assert.equal(x,ctx.x,path);
      assert.equal(Object.getPrototypeOf(x),wrappers[n] ?? base,path);
      assert.ok(!seen.includes(x),path);
      if (n !== 0) assert.equal(Reflect.apply(unwrap[n],x,[]),[null,1,true,"1+1"][n],path);
    }
    if (spec.kind === "assign") assert.equal(args[0],ctx.x,path);
    if (spec.kind === "identity") assert.equal(args[0],[1,1,true,null,undefined][n],path);
    if (spec.kind === "primitive") assert.equal(args[0],[1,1,"1",2][n],path);
    if (!["wrapper","assign","identity","primitive"].includes(spec.kind)) {
      assert.equal(args[0],undefined,path);
    }
    seen.push(args[0]);
  }
  return {check,seen};
}

function observeSame(ctx,path,spec) {
  if (spec.direct) return sameChecks(ctx,path,[]);
  const labels = {
    assign:["AssignmentExpression","IdentifierReference"],
    primitive:["AssignmentExpression","NumericLiteral","StringLiteral","UpdateExpression"],
    wrapper:["ordinary object","Number object","Boolean object","String object"],
    identity:["Reference","number","boolean","null","undefined"],
  }[spec.kind];
  const {check,seen} = checker(ctx,path,spec);
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,receiver,args) {
    assert.equal(receiver,ctx.assert,path);
    assert.equal(args.length,labels ? 3 : 2,path);
    if (labels) assert.equal(args[2],labels[seen.length],path);
    assert.equal(args[0],args[1],path);
    check(args);
    const out = Reflect.apply(fn,receiver,args);
    assert.equal(out,undefined,path);
    return out;
  }});
  return () => assert.equal(seen.length,spec.probes,path);
}

// A proxy would destroy direct eval reference semantics. Only genuinely
// indirect calls and non-string identity checks use this supplemental trace.
function watch(ctx,path,spec) {
  const {check,seen} = checker(ctx,path,spec);
  const original = ctx.eval;
  ctx.eval = new Proxy(original,{apply(fn,receiver,args) {
    assert.equal(receiver,undefined,path);
    assert.equal(args.length,1,path);
    const value = Reflect.apply(fn,receiver,args);
    if (!spec.identity) assert.equal(typeof args[0],"string",path);
    else {
      assert.notEqual(typeof args[0],"string",path);
      assert.equal(value,args[0],path);
    }
    check([value]);
    return value;
  }});
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(seen.length,spec.probes,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const original = ctx.eval;
  const stringProto = ctx.String.prototype, unwrap = stringProto.valueOf;
  const base = ctx.Object.prototype;
  const clean = noFailure(ctx,path), checked = observeSame(ctx,path,spec);
  for (const name of ["x","y","e"]) assert.equal(name in ctx,false,path);
  return completion => {
    clean();
    checked();
    assert.equal(completion,undefined,path);
    assert.equal(ctx.eval,original,path);
    assert.equal("e" in ctx,false,path);
    if (spec.kind === "assign") {
      assert.equal(Object.getPrototypeOf(ctx.x),base,path);
      expectData(path,ctx,"x",ctx.x,true,true,false);
      expectData(path,ctx,"y",ctx.x,true,true,false);
    } else {
      assert.equal("y" in ctx,false,path);
      if (spec.kind === "wrapper") {
        assert.equal(Object.getPrototypeOf(ctx.x),stringProto,path);
        assert.equal(Reflect.apply(unwrap,ctx.x,[]),"1+1",path);
        expectData(path,ctx,"x",ctx.x,true,true,false);
      } else if (spec.kind === "primitive" || spec.kind === "identity") {
        expectData(path,ctx,"x",spec.kind === "primitive" ? 2 : 1,true,true,false);
      } else if (spec.kind === "variable" && (!spec.direct || mode === "sloppy")) {
        expectData(path,ctx,"x",1,true,true,true);
      } else assert.equal("x" in ctx,false,path);
    }
    if (!spec.direct || spec.identity) trace(row,mode,spec,source,other => watch(other,path,spec));
  };
}

export const evalResult = makeObserver(select(cases,"evalResult"),monitor);
