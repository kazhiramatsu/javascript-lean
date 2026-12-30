import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select } from "./function-checked.mjs";
import { nestedScripts } from "./global-script-host.mjs";

const cases = new Map([
  ["test/language/global-code/decl-lex-configurable-global.js",{"sha256":"58715d3927cb0ad6c52237ae01d562e9955032270d76c8430a68020129ec7486","kind":"array","probes":5,"profile":"globalLayer"}],
  ["test/language/global-code/decl-lex-deletion.js",{"sha256":"bf32f4fc4fe773cbdef7c2485de25e9ae29dcc2f18a744d3c14c1d36078d611f","kind":"erase","probes":3,"profile":"globalLayerSloppy"}],
  ["test/language/global-code/decl-lex.js",{"sha256":"ef43dfb6d8f434b98a69ce175c6c2b1546e3197d72848813fdd64451ca61dc9e","kind":"assign","probes":7,"profile":"globalLayer"}],
  ["test/language/global-code/script-decl-lex-deletion.js",{"sha256":"7c5897c62f2916aed46989424cc28b5bda3e0b9fab550b3da942779b01800946","kind":"erase","probes":3,"profile":"globalLayerSloppy","nested":true}],
  ["test/language/global-code/script-decl-lex.js",{"sha256":"7e2539d5d96b1dd324a4f29c3f2da21c9a5dfd3e04b2baebc0ce108a04f4d016","kind":"assign","probes":7,"profile":"globalLayer","nested":true}],
]);

const profiles = new Map([
  ["globalLayer",{flags:[],modes:["sloppy","strict"]}],
  ["globalLayerSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
export const {verifyEval,requireSource} = pinned(cases,profiles);

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const {kind,nested} = spec;
  const fn = ctx.Function.prototype, obj = ctx.Object.prototype;
  const globals = ["test262let","test262const","test262class","descriptor"];
  for (const k of globals) assert.equal(k in ctx,false,path);
  const ArrayCtor = ctx.Array, TypeErr = ctx.TypeError;
  const verify = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  const locked = nested && kind === "assign";
  const statements = kind === "erase" ?
    ["let test262let;","const test262const = null;","class test262class {}"] :
    ["let test262let = 1;","const test262const = 3;","class test262class {}"];
  const script = nestedScripts(ctx,path,!nested ? [] : statements.map(text=>({
    text,before() { assert.equal(Object.isExtensible(ctx),!locked,path); }
  })));
  return result => {
    script();
    verify();
    for (const k of globals) assert.equal(k in ctx,false,path);
    assert.equal(Object.isExtensible(ctx),!locked,path);
    if (kind === "array") {
      probes.same(undefined);
      probes.same("function");
      probes.same(true);
      probes.same(false);
      probes.same(true);
      assert.equal(result,undefined,path);
      assert.equal(typeof ArrayCtor,"function",path);
      const observed = new Script("({ binding: Array, descriptor })").runInContext(ctx,{timeout:1000});
      const d = Object.getOwnPropertyDescriptor(ctx,"Array");
      assert.equal(observed.binding,undefined,path);
      assert.equal(Object.getPrototypeOf(observed.descriptor),obj,path);
      assert.deepEqual({...observed.descriptor},d,path);
      assert.deepEqual(d,{value:ArrayCtor,writable:true,configurable:true,enumerable:false},path);
      probes.finish(spec.probes);
      return;
    }
    const values = new Script("[test262let,test262const,test262class]").runInContext(ctx,{timeout:1000});
    assert.equal(values.length,3,path);
    if (kind === "erase") {
      probes.finish(0);
      assert.equal(mode,"sloppy",path);
      assert.equal(values[0],undefined,path);
      assert.equal(values[1],null,path);
      assert.equal(values[2],result,path);
      assert.equal(typeof result,"function",path);
      assert.equal(Object.getPrototypeOf(result),fn,path);
      assert.equal(result.name,"test262class",path);
      assert.equal(result.length,0,path);
      assert.equal(Object.getPrototypeOf(result.prototype),obj,path);
      assert.equal(result.prototype.constructor,result,path);
      assert.equal(Object.getOwnPropertyDescriptor(result,"prototype").writable,false,path);
      return;
    }
    assert.equal(kind,"assign",path);
    assert.equal(result,undefined,path);
    assert.deepEqual([...values],[2,3,5],path);
    probes.same(2,"`let` binding is mutable");
    probes.same(false,"property not created on the global object (let)");
    probes.throws(TypeErr,"`const` binding is strictly immutable");
    probes.same(3,"`const` binding cannot be modified");
    probes.same(false,"property not created on the global object (const)");
    probes.same(5,"`class` binding is mutable");
    probes.same(false,"property not created on the global object (class)");
    probes.finish(spec.probes);
  };
}

export const globalLayer = makeObserver(select(cases,"globalLayer"),monitor);
export const globalLayerSloppy = makeObserver(select(cases,"globalLayerSloppy"),monitor);
