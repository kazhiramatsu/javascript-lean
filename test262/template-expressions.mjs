import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { expectData } from "./annex-eval-common.mjs";

import { orderedThrows } from "./eval-syntax.mjs";

const cases = new Map([
  ["test/language/expressions/template-literal/literal-expr-abrupt.js",{"sha256":"cb2148112dfec7a53b7d77e0f9e0157ca29612f1105f7e3bf269898cfde10e5b","kind":"abrupt0","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/literal-expr-function.js",{"sha256":"a1b1eb318079b0fc78749ed8bacf64ea5e663d6228f5b2c34349773cdf2c6e27","kind":"fn0","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/literal-expr-member-expr.js",{"sha256":"5fee21b3bc1956a3f72f48c4434f1640744a5ecdbc2cd6cc8bd134016c695495","kind":"member0","probes":4,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/literal-expr-method.js",{"sha256":"e064bf1bd5295a196117d01191f2f5f6935b7551f5c8182f10f4bcb287a99755","kind":"method0","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/literal-expr-obj.js",{"sha256":"3aeb6bf98a697df8cb141bd0a583e056ac848535e44ee01d9b1fe532779cc9db","kind":"obj0","probes":8,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/literal-expr-primitive.js",{"sha256":"b7434c3258ab9b2cd995da99a49196b7530db641e867882de07f4a92ebff069a","kind":"primitive0","probes":2,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/literal-expr-template.js",{"sha256":"983cb080b4f9785a2f56555877d0df165fc6feff6af203babc57feb9de273e33","kind":"nested0","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/literal-expr-tostr-error.js",{"sha256":"8c970809a3f560c0fbacf0b3543b4a30930aff7781edec21af23bb2dc0067b13","kind":"stringError0","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-many-expr-abrupt.js",{"sha256":"17f9c5fa7756cff0ab8c9c5ba386dcda794020e1ab1f27dcb7ffbc8d2a871e14","kind":"abrupt1","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-many-expr-function.js",{"sha256":"f0b935aca2aa4280b300ee64bd9f25e36cf8a1eaff415d77885eaa66847888d7","kind":"fn1","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-many-expr-member-expr.js",{"sha256":"860ddf126590d30ab6738175df398064a787d9d521fec0ed60058f40112c86fe","kind":"member1","probes":4,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-many-expr-method.js",{"sha256":"cbbe22ca755683681c68f2c48526cbd33c2dc7b98a9bd5b90cd9114545d34d7e","kind":"method1","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-many-expr-obj.js",{"sha256":"2023b4fe1a8872e080e5eaa31c4afca821048941b0d2d277caaaa06f8ea2e433","kind":"obj1","probes":8,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-many-expr-primitive.js",{"sha256":"2d877f6bc37755dce5c81e024e68d87f718dc5cb8418dd1181fa9d83a2b6c4c1","kind":"primitive1","probes":2,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-many-expr-template.js",{"sha256":"8d45636b3a992aa65b85439538abebd8b640d5f53808a304b95873ee309904c1","kind":"nested1","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-many-expr-tostr-error.js",{"sha256":"b07f0ae50ba53bb3dfb7a0a4f1de2718e810621cc4a29d0eb58f3dceeb87bca9","kind":"stringError1","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-one-expr-abrupt.js",{"sha256":"7eb9d92baed08d0cdf85a2b017a6ec78c7f169acbb6d482b33bd5cfa836f3eeb","kind":"abrupt2","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-one-expr-function.js",{"sha256":"916bfb308e4bae2d949c8cd9c5ad7ce55e8def44ea2988b985e06f0e906f10f7","kind":"fn2","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-one-expr-member-expr.js",{"sha256":"55c6f9c0df9d516bb843a342c134cf29047bec4db10ab6f8d79e178ea8560bba","kind":"member2","probes":4,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-one-expr-method.js",{"sha256":"6d3b12a1d7d737d44a09cb7707ef54ec31c49d67f45435a76cdc61e981f3c18e","kind":"method2","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-one-expr-obj.js",{"sha256":"80ba3b3caa6882980e421f76fc4bbf09624cc8454be722ae0bead00dd87f3eda","kind":"obj2","probes":8,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-one-expr-primitive.js",{"sha256":"bbbdb3f59bb35745d0e6b031f90a5cc3148089fed135ff5486a9d4a8d1eced7e","kind":"primitive2","probes":2,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-one-expr-template.js",{"sha256":"af7f03f94cf87b7fccdb47e10f9b8ae042be3e6d558346f141e5d297064d40ee","kind":"nested2","probes":1,"profile":"templateExpressions"}],
  ["test/language/expressions/template-literal/middle-list-one-expr-tostr-error.js",{"sha256":"d70f059a9f38ce2bb58f15a3989888a9924eb7e45d522b24987d88234c8efc40","kind":"stringError2","probes":1,"profile":"templateExpressions"}],
]);


function expected(group,layer) {
  const prefix = ["foo ","0 1 ","0 "][layer];
  const pairs = [], eq = (value,...extra) => pairs.push([value,value,...extra]);
  const bar = x => prefix + x + " bar";
  switch (group) {
    case "fn": eq(prefix + "result" + (layer === 0 ? " bar" : "")); break;
    case "method": eq(bar("result")); break;
    case "primitive":
      eq(bar("5"),"number value");
      eq(bar("string"),"string value");
      break;
    case "member":
      eq(bar("5"),"number value property");
      for (const suffix of [""," (single-quote string dereference)"," (double-quote string dereference)"])
        eq(bar("stringValue"),"string value property" + suffix);
      break;
    case "obj":
      for (const value of ["[object Object]",'"own" toString'])
        for (let i=0;i<4;i++)
          eq((layer === 0 ? (i%2 ? "1" : "") : prefix) + value + (i>=2 ? "2" : ""));
      break;
    case "nested": eq(prefix+"bar 5 baz qux"); break;
    case "abrupt": case "stringError": break;
    default: assert.fail("Unknown template group: " + group);
  }
  return pairs;
}

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(row.includes.length,0,path);
  const group = spec.kind.slice(0,-1), layer = Number(spec.kind.at(-1));
  const objectProto = ctx.Object.prototype;
  const functionProto = ctx.Function.prototype;
  const original = objectProto.toString;
  const ctor = ctx.Test262Error;
  const throwing = group === "abrupt" || group === "stringError";
  const comparisons = expected(group,layer);
  assert.equal(comparisons.length + Number(throwing),spec.probes,path);
  const compare = sameChecks(ctx,path,comparisons);
  const errors = new Set();
  const exceptions = orderedThrows(ctx,path,ctor,error => {
    assert.ok(!errors.has(error),path);
    errors.add(error);
  });
  const clean = throwing ? null : noFailure(ctx,path);
  const all = ["fn","object","plain","custom","obj"];
  for (const name of all) assert.ok(!(name in ctx),path);
  function callable(f,name) {
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),functionProto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",0,false,false,true);
  }
  function record(value,fields) {
    assert.equal(Object.getPrototypeOf(value),objectProto,path);
    assert.deepEqual(Reflect.ownKeys(value),Object.keys(fields),path);
    for (const [key,v] of Object.entries(fields)) expectData(path,value,key,v,true,true,true);
  }
  return result => {
    assert.equal(result,undefined,path);
    compare();
    exceptions(Number(throwing));
    if (throwing) assert.equal(ctx.Test262Error,ctor,path);
    else clean();
    assert.equal(objectProto.toString,original,path);
    const bound = new Map();
    if (group === "fn") {
      callable(ctx.fn,"fn");
      bound.set("fn",ctx.fn);
    }
    if (group === "member" || group === "method") {
      const obj = ctx.object;
      if (group === "member") record(obj,{number:5,string:"stringValue"});
      else { record(obj,{fn:obj.fn}); callable(obj.fn,"fn"); }
      bound.set("object",obj);
    }
    if (group === "obj" || group === "stringError") {
      const key = throwing ? "obj" : "custom";
      const obj = ctx[key];
      record(obj,{toString:obj.toString});
      callable(obj.toString,"toString");
      bound.set(key,obj);
      if (!throwing) {
        assert.notEqual(ctx.plain,obj,path);
        record(ctx.plain,{});
        assert.equal(ctx.plain.toString,original,path);
        bound.set("plain",ctx.plain);
      }
    }
    bindings(ctx,path,all,bound);
  };
}

export const templateExpressions = makeObserver(cases,monitor);
