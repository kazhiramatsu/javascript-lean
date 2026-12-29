import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select } from "./function-checked.mjs";


const cases = new Map([
  ["test/language/function-code/S10.1.6_A1_T1.js",{"sha256":"73a52d1bc5bd0f2187728c70f99b27c52d3cc9727af8921d13c0050632ac6b4c","profile":"callActivationSloppy","kind":0,"probes":0}],
  ["test/language/function-code/S10.2.1_A1.js",{"sha256":"8a007e294faf2e5108c49bdc705c019a36c864afe3ab02cbf8c9f473c5e06926","profile":"callActivation","kind":1,"probes":0}],
  ["test/language/function-code/S10.2.1_A2.js",{"sha256":"8e38c9bcf1adb79af08351fb6422f61ee35cb737fad83c7720ee95f36d1b1ff3","profile":"callActivationSloppy","kind":2,"probes":0}],
  ["test/language/function-code/S10.2.1_A3.js",{"sha256":"aebe618f89cbf69bd2258d123c813b2bc9dbbd3ac4460732c5bac482caa19d5f","profile":"callActivationSloppy","kind":3,"probes":0}],
  ["test/language/function-code/S10.2.1_A4_T1.js",{"sha256":"e2281ecf2e3af39f6a189679f6f4711e510b71f12fa3eac6ad40c3d4015fd6c8","profile":"callActivationSloppy","kind":4,"probes":0}],
  ["test/language/function-code/S10.2.1_A4_T2.js",{"sha256":"a0602c9f507139f9b54acfd382559fd92c5ce672e3fc006fc07ae76c2ff1c754","profile":"callActivation","kind":5,"probes":2}],
  ["test/language/function-code/S10.2.1_A5.1_T1.js",{"sha256":"8e92db5bc087df5633d8c124c0aa45abac44f37b0649394e1f4e5623c689d433","profile":"callActivation","kind":6,"probes":2}],
  ["test/language/function-code/S10.2.1_A5.1_T2.js",{"sha256":"9d70dfe9fd6565841b92c84f2e9d06ce1c153a617983838f539c4cf13b407015","profile":"callActivation","kind":7,"probes":2}],
  ["test/language/function-code/S10.2.1_A5.2_T1.js",{"sha256":"b8e2e06f71342d39d29da2a3b6de4c201631b96c478e2bc87937f2ec6be7560b","profile":"callActivation","kind":8,"probes":2}],
  ["test/language/function-code/S10.4.3_A1.js",{"sha256":"70858b4ba1664c9250a9c0930271c32eaa386fdfcfd908c3704d004fea225816","profile":"callActivationStrict","kind":9,"probes":0}],
  ["test/language/function-code/S10.4A1.1_T2.js",{"sha256":"fa4caea4c5205b0c902d0eddfc9d3caf07bf0da7f6d17d7b21885f493ae736a7","profile":"callActivation","kind":10,"probes":0}],
  ["test/language/function-code/S10.4_A1.1_T1.js",{"sha256":"daf487c6e40317fdc54decf2036444cb679a1f4532cffa66f5d813af7370bc30","profile":"callActivation","kind":11,"probes":0}],
]);

const profiles = new Map([
  ["callActivation",{flags:[],modes:["sloppy","strict"]}],
  ["callActivationStrict",{flags:["onlyStrict"],modes:["strict"]}],
  ["callActivationSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
export const {verifyEval,requireSource} = pinned(cases,profiles);

function ordinary(path,ctx,name,arity,fnProto,objectProto) {
  const f = ctx[name];
  assert.equal(typeof f,"function",path);
  expectData(path,ctx,name,f,true,true,false);
  assert.equal(Object.getPrototypeOf(f),fnProto,path);
  expectData(path,f,"name",name,false,false,true);
  expectData(path,f,"length",arity,false,false,true);
  expectData(path,f,"prototype",f.prototype,true,false,false);
  assert.equal(Object.getPrototypeOf(f.prototype),objectProto,path);
  expectData(path,f.prototype,"constructor",f,true,false,true);
}


function monitor(ctx,row,mode,spec,source) {
  const {path} = row, n = spec.kind;
  requireSource(row,spec,source);
  const fn = ctx.Function.prototype, base = ctx.Object.prototype;
  const clean = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  const variables = ["x","y","that","f","f1","f2","f3"];
  for (const name of variables) assert.equal(name in ctx,false,path);
  return result => {
    clean();
    assert.equal(result,undefined,path);
    const expected = [];
    const arities = [[1],[2,3],[2,3,2],[4],[1,1,0],[0,0],[0,0],[1,1],[1,1]][n];
    if (arities) {
      for (const [i,arity] of arities.entries()) {
        const name = "f"+(i+1);
        ordinary(path,ctx,name,arity,fn,base);
        expected.push(name);
      }
    } else if (n === 9) {
      expectData(path,ctx,"that",undefined,true,true,false);
      expected.push("that");
    } else {
      assert.ok(n === 10 || n === 11,path);
      ordinary(path,ctx,"f",n === 10 ? 1 : 0,fn,base);
      expectData(path,ctx,"y",n === 10 ? undefined : 0,true,true,false);
      expected.push("f","y");
    }
    for (const name of variables) assert.equal(Object.hasOwn(ctx,name),expected.includes(name),path);
    switch (n) {
      case 5: probes.same(fn); probes.same("function"); break;
      case 6: case 7: probes.same("undefined"); probes.same(undefined); break;
      case 8: probes.same("number"); probes.same(1); break;
    }
    probes.finish(spec.probes);
  };
}

export const callActivation = makeObserver(select(cases,"callActivation"),monitor);
export const callActivationSloppy = makeObserver(select(cases,"callActivationSloppy"),monitor);
export const callActivationStrict = makeObserver(select(cases,"callActivationStrict"),monitor);
