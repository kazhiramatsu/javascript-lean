import assert from "node:assert/strict";
import { bindings, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/switch/S12.11_A1_T1.js",{"sha256":"f2e41a32eb72b90d8c45b848ea9a97e0a4942b039d9f19d1e82ee006af309eb7","kind":"basic","probes":10}],
  ["test/language/statements/switch/S12.11_A1_T2.js",{"sha256":"d53b52dddfd8e4cc91e75f08e3c4be5c94ddf16ebab6b8773b1688053d35a29a","kind":"boxed","probes":11}],
  ["test/language/statements/switch/S12.11_A1_T3.js",{"sha256":"83be074016845171f7b6b168657fbd2928b9cf41992df5f3f842d42211ffb963","kind":"nan","probes":12}],
  ["test/language/statements/switch/S12.11_A1_T4.js",{"sha256":"4fe9961bb146c5c7547d33b3d96a55b87fd86886eed064e1298b4442074fc638","kind":"predicate","probes":9}],
  ["test/language/statements/switch/S12.11_A4_T1.js",{"sha256":"0bd5c02dec302cc551ede955b52293d3aa78871cc6c32c407c5defcb5346abc5","kind":"nested","probes":1}],
]);


function probes(ctx,kind) {
  switch (kind) {
    case "basic":
      return [[0,6],[1,4],[2,56],[3,48],[4,64],[true,32],[false,32],[null,32],[undefined,32],["0",32]];
    case "boxed":
      return [[0,6],[1,512],[2,32],[3,48],[4,64],[true,32],[false,32],[null,32],[undefined,32],["0",32],[ctx.x,128]];
    case "nan":
      return [[0,6],[1,4],[2,56],[3,48],[4,32],[5,512],[true,32],[false,32],[null,192],[undefined,1024],[NaN,32],[Infinity,768]];
    case "predicate":
      return [[ctx.n,6],[ctx.parseInt,32],[ctx.isNaN,128],[true,32],[false,48],[null,192],[undefined,1024],[NaN,32],[Infinity,768]];
    case "nested":
      return [[0,6]];
    default:
      assert.fail(kind);
  }
}

function effects(ctx,path,kind) {
  const boxes = [], numbers = [], calls = [];
  const Native = ctx.Number;
  ctx.Number = new Proxy(Native,{
    construct(fn,args,target) {
      assert.equal(target,ctx.Number,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],2,path);
      const value = Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(value),Native.prototype,path);
      assert.equal(Native.prototype.valueOf.call(value),2,path);
      assert.ok(!boxes.includes(value),path);
      boxes.push(value);
      return value;
    },
    apply(fn,receiver,args) {
      assert.equal(args.length,1,path);
      assert.equal(args[0],false,path);
      const value = Reflect.apply(fn,receiver,args);
      assert.equal(value,0,path);
      numbers.push(value);
      return value;
    }
  });
  ctx.isNaN = new Proxy(ctx.isNaN,{
    apply(fn,receiver,args) {
      assert.equal(args.length,1,path);
      const result = Reflect.apply(fn,receiver,args);
      calls.push([args[0],result]);
      return result;
    }
  });
  return output => {
    assert.equal(output,undefined,path);
    // x, then a fresh wrapper for every call except the initial hit on 0.
    assert.equal(boxes.length,kind === "boxed" ? 11 : 0,path);
    if (kind === "boxed") assert.equal(boxes[0],ctx.x,path);
    assert.equal(numbers.length,kind === "predicate" ? 1 : 0,path);
    const expected = kind === "predicate"
      ? [[ctx.parseInt,true],[ctx.isNaN,true],[true,false],[false,false],
          [null,false],[undefined,true],[NaN,true],[Infinity,false]]
      : [];
    assert.equal(calls.length,expected.length,path);
    for (const [i,[input,result]] of expected.entries()) {
      assert.equal(calls[i][0],input,path);
      assert.equal(calls[i][1],result,path);
    }
  };
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row;
  const clean = noFailure(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    clean();
    const expected = new Map([["SwitchTest",ctx.SwitchTest]]);
    assert.equal(typeof ctx.SwitchTest,"function",path);
    assert.equal(ctx.SwitchTest.length,1,path);
    assert.equal(ctx.SwitchTest.name,"SwitchTest",path);
    if (spec.kind === "boxed") {
      assert.equal(Object.getPrototypeOf(ctx.x),ctx.Number.prototype,path);
      assert.equal(ctx.Number.prototype.valueOf.call(ctx.x),2,path);
      expected.set("x",ctx.x);
    }
    if (spec.kind === "nested") expected.set("x",6);
    if (spec.kind === "predicate") expected.set("n",0);
    bindings(ctx,path,["SwitchTest","value","result","x","n"],expected);
    // Keep the native function identities and original realm unchanged
    // while the primary assertions execute. Probe effects separately.
    if (spec.kind === "boxed" || spec.kind === "predicate")
      instrument(row,mode,spec,source,other => effects(other,path,spec.kind));
    instrument(row,mode,spec,source,other => value => {
      assert.equal(value,undefined,path);
      const inputs = probes(other,spec.kind);
      assert.equal(inputs.length,spec.probes,path);
      for (const [arg,answer] of inputs) assert.equal(other.SwitchTest(arg),answer,path);
    });
  };
});
