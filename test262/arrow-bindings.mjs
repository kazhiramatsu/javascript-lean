import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/arrow-function/empty-function-body-returns-undefined.js",{"sha256":"56f655180bb1fd930caa43c81933fc7a53af6b836a6fd48c9d99d5bade13ffdf","kind":"empty","probes":1,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/expression-body-implicit-return.js",{"sha256":"d4268cc791620bd175d5ca507c040f174b5a3fda900cc85024a01e0bb8829f90","kind":"add","probes":1,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/low-precedence-expression-body-no-parens.js",{"sha256":"6e6d92c5e4d34909f05759aa6daef80b2499a93ff3e004f608c7a3814cd375a0","kind":"square","probes":1,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/object-literal-return-requires-body-parens.js",{"sha256":"d51bd2601c28ec0785c3425fcbcc550dac06e224eb7cb2723be1fcf5454f5c00","kind":"key","probes":1,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/statement-body-requires-braces-must-return-explicitly-missing.js",{"sha256":"6d05444748ffa3b379c67383bd164a6f4982e1d5c05b775b919774c72f017b5d","kind":"discard","probes":1,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/statement-body-requires-braces-must-return-explicitly.js",{"sha256":"28bbedeea97116287abc9999b823e2fff3ca737eaaa95f4a9f4d51f72c4a04a7","kind":"returned","probes":1,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-bindingidentifier-arguments.js",{"sha256":"2bdfe94529615c6a86426878c7126518831cc64b0b64483827543da4fec4840b","kind":"identity","probes":2,"profile":"arrowBindingsSloppy"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-bindingidentifier-concisebody-assignmentexpression.js",{"sha256":"c23bdffcc494cdb21440a0162d9c53c6a14bc2aed857349222942d832be5f227","kind":"identity","probes":2,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-bindingidentifier-concisebody-functionbody.js",{"sha256":"0d02ccae72725099d8eab41451f93bf8dd1c6ad049c0307105116455c41f615a","kind":"identity","probes":2,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-bindingidentifier-eval.js",{"sha256":"182ffea3ffc6c4dc03679a19ddd9887136a2e0e6ffcf76c760bc4596f510efa3","kind":"identity","probes":2,"profile":"arrowBindingsSloppy"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-bindingidentifier-lineterminator-concisebody-assignmentexpression.js",{"sha256":"caa402f7681f8bd2afab67c3b42416629ec02efa950226a8292e342579e2c0ed","kind":"identity","probes":2,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-bindingidentifier-lineterminator-concisebody-functionbody.js",{"sha256":"acacf80727da5a33dc2aa3fe19ed367be4f635f703c3b027c9bddcf1c699220a","kind":"identity","probes":2,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-bindingidentifier-yield.js",{"sha256":"7803a410cb967bdb27172c7b0a8a7ec27779e33ace737c3c41ae27dbeb155168","kind":"yieldOnly","probes":0,"profile":"arrowBindingsSloppy"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-concisebody-assignmentexpression.js",{"sha256":"d6502f655fd2428970ba73eabe4a66941c79b12862c90efb22839a24f2962fe7","kind":"identity","probes":2,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-concisebody-functionbody.js",{"sha256":"c984ff1830289e66a3d459ba2860d5ecf1f808211257888d348c20dea23c1809","kind":"identity","probes":2,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-formalparameters-arguments.js",{"sha256":"c9378d078c247254b5e77afa5367ee7d395464d10ace8551449d9e43e39b5944","kind":"identity","probes":2,"profile":"arrowBindingsSloppy"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-formalparameters-eval.js",{"sha256":"7916b06e023ad1466944a6c563b8b227737b5f7f995e4ae95c04008523c23eb0","kind":"identity","probes":2,"profile":"arrowBindingsSloppy"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-formalparameters-yield.js",{"sha256":"857a159cacc646b082e888ed66523e2f1a6ca736fad2ead960843506a67cf6e4","kind":"yieldCalled","probes":2,"profile":"arrowBindingsSloppy"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-includes-rest-concisebody-functionbody.js",{"sha256":"b50afc74a2882451eea2781bb8a3d8eb225044ed3e3aa3361df1dba13cf570d9","kind":"pair","probes":3,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-initialize-1.js",{"sha256":"78e90a05019d3903a5c22605bbed564b2f710359071424714d4e7349152d622b","kind":"default","probes":3,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-initialize-2.js",{"sha256":"04bcabcf8ab9cdfa8c5649e942be37a54ca9031b1f31c5ad98d207cc50c6d6f9","kind":"field","probes":3,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-lineterminator-concisebody-assignmentexpression.js",{"sha256":"d43494c8b2863e59be4b9f6a2695abef195e850b255c2ad496fc77c493941469","kind":"identity","probes":2,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-lineterminator-concisebody-functionbody.js",{"sha256":"1b9f02844eb6ea696c24f338c9e7baa82c09fb95d9b439c41ebe29529d6a48d4","kind":"identity","probes":2,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-rest-concisebody-functionbody.js",{"sha256":"86245a2cd8b4fb9f890ffd7ed9a41b1b28f3a03696ed8584258c6730b4219a4f","kind":"rest","probes":2,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/arrowparameters-cover-rest-lineterminator-concisebody-functionbody.js",{"sha256":"cc5f3bcc3354bd8075602387b220fcbd3fb20c7fd1ece3e9f3559114bce2d3a8","kind":"rest","probes":2,"profile":"arrowBindings"}],
  ["test/language/expressions/arrow-function/syntax/variations.js",{"sha256":"231de84181db2d11d8b1c1ca3a00c89268004061654a53baf4b0aa9a9b24fe55","kind":"immediate","probes":6,"profile":"arrowBindings"}],
]);


const names = ["af","empty","keyMaker","square","plusOne"];
const variables = {
  empty:"empty",add:"plusOne",square:"square",key:"keyMaker",
  discard:"plusOne",returned:"plusOne"
};
const values = {
  empty:[undefined],add:[2],square:[9],key:[1],
  discard:[undefined],returned:[2],identity:["function",1],
  yieldOnly:[],yieldCalled:["function",1],pair:["function",1,2],
  default:["function",1,2],field:["function",1,2],
  rest:["function",3],immediate:[1,2,3,4,5,6]
};

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const {kind,profile,probes} = spec;
  assert.equal(row.includes.length,0,path);
  if (profile === "arrowBindingsSloppy") assert.equal(mode,"sloppy",path);
  const readings = values[kind];
  assert.equal(readings.length,probes,path);
  const name = kind === "immediate" ? undefined : (variables[kind] ?? "af");
  const length = ["rest","empty","default"].includes(kind) ? 0 : 1;
  const proto = ctx.Function.prototype;
  const previousEval = ctx.eval;
  const clean = noFailure(ctx,path);
  const checked = sameChecks(ctx,path,readings.map(x => [x,x]));
  return result => {
    assert.equal(result,undefined,path);
    clean();
    checked();
    assert.equal(ctx.eval,previousEval,path);
    assert.equal(Object.hasOwn(ctx,"arguments"),false,path);
    bindings(ctx,path,names,new Map(name ? [[name,ctx[name]]] : []));
    if (name) {
      const fn = ctx[name];
      assert.equal(typeof fn,"function",path);
      assert.equal(Object.getPrototypeOf(fn),proto,path);
      assert.equal(Object.isExtensible(fn),true,path);
      assert.equal(Object.hasOwn(fn,"prototype"),false,path);
      expectData(path,fn,"name",name,false,false,true);
      expectData(path,fn,"length",length,false,false,true);
    }
  };
}

function profile(name) {
  return makeObserver(new Map([...cases].filter(([,spec]) => spec.profile === name)),monitor);
}

export const arrowBindings = profile("arrowBindings");
export const arrowBindingsSloppy = profile("arrowBindingsSloppy");
