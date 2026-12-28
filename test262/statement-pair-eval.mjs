import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { pinned } from "./function-checked.mjs";
import { capturePair } from "./statement-pair.mjs";

const cases = new Map([
  ["test/language/statementList/eval-block-array-literal-with-item.js",{"sha256":"e08bc1d6e19141382938fdfa4f4dcc31be7a45bc2fc6a6908205bc886af74a65","head":"block","last":"element","profile":"statementPairEval","dynamic":true,"probes":3}],
  ["test/language/statementList/eval-block-array-literal.js",{"sha256":"42e5a6d69ed667a9b4288814c4548b61c959e9cc3cdf5718cf58278d434c31f4","head":"block","last":"empty","profile":"statementPairEval","dynamic":true,"probes":2}],
  ["test/language/statementList/eval-block-arrow-function-assignment-expr.js",{"sha256":"23c4a766dfc8b48c05658a7a7f4f87ffdcb6acee22e78acdaf297e2ceff4a68b","head":"block","last":"expression","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-block-arrow-function-functionbody.js",{"sha256":"dc3a9e8d8160605bc7fe6edd983f186f49d1fa8de566adfd7f606a9273cff5c4","head":"block","last":"body","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-block-block-with-labels.js",{"sha256":"ab06ec168a8f8d9dd6ee9903ba823a1cc99fc661ce880716ebeef8d2b69e0390","head":"block","last":"labelled","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-block-block.js",{"sha256":"c5547c1952fe626e543f1e1e855c013e0d7d3b723a737eadbc8567cb82e52142","head":"block","last":"block","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-block-expr-arrow-function-boolean-literal.js",{"sha256":"fbbcb22e764a28d6a873c71aa4cac0268ec26ab2d43433f126a548670e3ecb57","head":"block","last":"comma","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-block-let-declaration.js",{"sha256":"c3a9710c6583d4c41ccbebb289ac8c302fde4dac4cdc25687297f1d64167a627","head":"block","last":"bindings","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-block-with-statment-array-literal-with-item.js",{"sha256":"099b8653827981f663fe42f3bd323c013925d5f590c72b92aee1313c8102e6c0","head":"labelled","last":"element","profile":"statementPairEval","dynamic":true,"probes":0}],
  ["test/language/statementList/eval-block-with-statment-array-literal.js",{"sha256":"85156ef1f983ca04882f70fc6ca6cce835aa76dd9c911ef610a666b8edb74246","head":"labelled","last":"empty","profile":"statementPairEval","dynamic":true,"probes":0}],
  ["test/language/statementList/eval-block-with-statment-arrow-function-assignment-expr.js",{"sha256":"1befab779e060146dadd149a5ba93db24e6acaf9e27321c2d31ad72b523b6d92","head":"labelled","last":"expression","profile":"statementPairEval","dynamic":true,"probes":0}],
  ["test/language/statementList/eval-block-with-statment-arrow-function-functionbody.js",{"sha256":"1e69551384675d70adbb28ec4f799fe242c2388faec1e81f48a513978c4db8a0","head":"labelled","last":"body","profile":"statementPairEval","dynamic":true,"probes":0}],
  ["test/language/statementList/eval-block-with-statment-block-with-labels.js",{"sha256":"451ec14fb0f3e497080097be81d551393ca2ed07182954b4096dc0bd1faddc98","head":"labelled","last":"labelled","profile":"statementPairEval","dynamic":true,"probes":0}],
  ["test/language/statementList/eval-block-with-statment-block.js",{"sha256":"52b7227ad4a26a383998b44b9cf89433fc991c3157d1bf8a3f9ea096e6a6269f","head":"labelled","last":"block","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-block-with-statment-expr-arrow-function-boolean-literal.js",{"sha256":"32de5ab73ae0fb0f24ff567f1b8cceefd59b94b1e2fe67472a411c3ae5ef502f","head":"labelled","last":"comma","profile":"statementPairEval","dynamic":true,"probes":0}],
  ["test/language/statementList/eval-block-with-statment-let-declaration.js",{"sha256":"b3dae5b1845eb7828f80c01372ce4f3d09820fc220420740d04be9d14fae2c50","head":"labelled","last":"bindings","profile":"statementPairEval","dynamic":true,"probes":0}],
  ["test/language/statementList/eval-class-array-literal-with-item.js",{"sha256":"d72ca3f66b2b4bc766c45eb3f998192aa345b3f70819c49d652a8a802ecbb3c5","head":"cls","last":"element","profile":"statementPairEval","dynamic":true,"probes":3}],
  ["test/language/statementList/eval-class-array-literal.js",{"sha256":"de489036ab69596a35dae3ab835371862b362512fe80fca40dea43b446b44446","head":"cls","last":"empty","profile":"statementPairEval","dynamic":true,"probes":2}],
  ["test/language/statementList/eval-class-arrow-function-assignment-expr.js",{"sha256":"2db3f72fb64d8e564a3089aa4e39bd5bd941ecb222bc78e39eb0237b7be8f275","head":"cls","last":"expression","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-class-arrow-function-functionbody.js",{"sha256":"3163a5197c2e0e7e7483aa5ee9be1caf8c785d51b990c09c42330280634daf49","head":"cls","last":"body","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-class-block-with-labels.js",{"sha256":"6529774f6fac737b5d4c25f156a10eb6c0ca64864589be9838568a2b498f0d27","head":"cls","last":"labelled","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-class-block.js",{"sha256":"f133499b2d8e1ba0dae90dd4e480cbe7cfcac4c39b6dabaf5bae48d6c86ea3bc","head":"cls","last":"block","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-class-expr-arrow-function-boolean-literal.js",{"sha256":"43524f0fff9a3bba384ff21b176b954f5847385ccd39f598c56ceb6b8302bfd1","head":"cls","last":"comma","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-class-let-declaration.js",{"sha256":"814dc2708e111d7ccb2b61e0603eb902a029a495a8dbce44f197be7243b902c1","head":"cls","last":"bindings","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-fn-array-literal-with-item.js",{"sha256":"8b119c37882555f3eaf7a5fcde1307fe161fabcbf080ad2e5697a0d27dd05f60","head":"fn","last":"element","profile":"statementPairEval","dynamic":true,"probes":3}],
  ["test/language/statementList/eval-fn-array-literal.js",{"sha256":"61de6372c2c33e0a3b371633f5133ede396411d9c7e449016d29246d7d957d68","head":"fn","last":"empty","profile":"statementPairEval","dynamic":true,"probes":2}],
  ["test/language/statementList/eval-fn-arrow-function-assignment-expr.js",{"sha256":"61bcef0a355562f89b31dbc92efd8a5eb9ad27837e7be2216fa771c8a5f3413a","head":"fn","last":"expression","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-fn-arrow-function-functionbody.js",{"sha256":"2d5e84d9aba9581829ac9fb2884a9b33238483421f7fb3a9e302287bde8c03ea","head":"fn","last":"body","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-fn-block-with-labels.js",{"sha256":"5cc4f4a3c011d84d6556ef14d019796f392806453d4d7075afc09fbfb2f3fac1","head":"fn","last":"labelled","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-fn-block.js",{"sha256":"709231b54f38ed0f667d6c1fb42613f6ef1b660b0757a7a4427adaf9991571de","head":"fn","last":"block","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-fn-expr-arrow-function-boolean-literal.js",{"sha256":"fdbbca38460c6fbd6e1d9abeac4de3403d7044d08a2e8bfabb1dcd3230e00999","head":"fn","last":"comma","profile":"statementPairEval","dynamic":true,"probes":1}],
  ["test/language/statementList/eval-fn-let-declaration.js",{"sha256":"2a37bbc62f77a4dd84f7a7ab8bb4d339b5bfbae23db3feb3b53a8e35731aa15c","head":"fn","last":"bindings","profile":"statementPairEval","dynamic":true,"probes":1}],
]);

const {verifyEval,permitsEval,requireSource} = pinned(cases,new Map([
  ["statementPairEval",{flags:["generated"],modes:["sloppy","strict"]}]
]));
export {verifyEval,permitsEval};

function expected({head,last},arrayPrototype) {
  if (head === "labelled") return last === "block" ? [[3000,3000]] : [];
  switch (last) {
    case "block": return [[undefined,undefined]];
    case "empty": return [[arrayPrototype,arrayPrototype],[0,0]];
    case "element": return [[arrayPrototype,arrayPrototype],[1,1],[42,42]];
    case "labelled":
      return [[42,42,"it does not evaluate to an Object with the property x"]];
    case "expression": case "body": case "comma": case "bindings": return [[42,42]];
    default: assert.fail(last);
  }
}

function install(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const inspect = capturePair(ctx,path,mode,spec,true);
  const calls = expected(spec,ctx.Array.prototype);
  assert.equal(calls.length,spec.probes,path);
  const finish = sameChecks(ctx,path,calls);
  return value => {
    finish();
    expectData(path,ctx,"result",ctx.result,true,true,false);
    if (spec.head === "labelled") expectData(path,ctx,"expected",3000,true,true,false);
    else assert.equal("expected" in ctx,false,path);
    assert.equal(value,mode === "strict" && calls.length === 0 ? "use strict" : undefined,path);
    inspect(ctx.result);
  };
}

export const statementPairEval = makeObserver(cases,install);
