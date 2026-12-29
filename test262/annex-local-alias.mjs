import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned, select } from "./function-checked.mjs";
import { noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/annexB/language/function-code/block-decl-nested-blocks-with-fun-decl.js",{"sha256":"83c12b9e0966e1ee76e0d51c8c1b9a6861881807a579c769629ce672d2e0c729","profile":"annexNested","kind":"nested","probes":1}],
  ["test/annexB/language/function-code/function-redeclaration-block.js",{"sha256":"8d4a3f259dabceeee101959aac117a19f5bfe9e374e1178b45f45a1142195d9e","profile":"annexDuplicate","kind":"duplicates","probes":0}],
  ["test/annexB/language/function-code/function-redeclaration-switch.js",{"sha256":"780859b6d92926f14a7aff5df1baadc06cf5fd535929a0de88bc1a4d2bad4d24","profile":"annexDuplicate","kind":"duplicateSwitch","probes":0}],
]);

export const annexNestedPath = "test/annexB/language/function-code/block-decl-nested-blocks-with-fun-decl.js";
const metadata = {flags:["noStrict"],modes:["sloppy"]};
const {verifyEval,requireSource} = pinned(cases,new Map([
  ["annexNested",metadata],["annexDuplicate",metadata]
]));

function validate(row,profile) {
  const {path} = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.includes,row.flags,row.modes,row.features,row.harness],
    ["positive",null,[],metadata.flags,metadata.modes,[],["assert.js","sta.js"]],path);
  return spec;
}

export function validateAnnexNested(row,profile) {
  assert.equal(profile,"annexNested",row.path);
  assert.equal(row.path,annexNestedPath,row.path);
  return validate(row,profile);
}

export const annexDuplicate = {paths:[...select(cases,"annexDuplicate").keys()]};

export function validateAnnexDuplicate(row) {
  return validate(row,"annexDuplicate");
}

function setup(row,spec,source,harness) {
  const {path} = row;
  assert.equal(verifyEval(row,spec.profile,harness),false,path);
  requireSource(row,spec,source);
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const name of row.harness) {
    new Script(harness.get(name),{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  for (const key of ["a","x","g","f"]) assert.equal(key in ctx,false,path);
  const proto = ctx.ReferenceError.prototype;
  const base = ctx.Object.prototype;
  const fnProto = ctx.Function.prototype;
  const read = source => new Script(source,{filename:path+"#check"}).runInContext(ctx,{timeout:1000});
  const missing = key => {
    assert.equal(key in ctx,false,path);
    assert.throws(() => read(key),e => Object.getPrototypeOf(e) === proto,path);
  };
  const call = new Script(source,{filename:path});
  return {ctx,base,fnProto,read,missing,start:() => call.runInContext(ctx,{timeout:1000})};
}

function callable(ctx,path,key,fnProto,base) {
  const f = ctx[key];
  assert.equal(typeof f,"function",path);
  expectData(path,ctx,key,f,true,true,false);
  assert.equal(Object.getPrototypeOf(f),fnProto,path);
  expectData(path,f,"name",key,false,false,true);
  expectData(path,f,"length",0,false,false,true);
  expectData(path,f,"prototype",f.prototype,true,false,false);
  assert.equal(Object.getPrototypeOf(f.prototype),base,path);
  expectData(path,f.prototype,"constructor",f,true,false,true);
  return f;
}


// Only the precise original SameValue(2,1) failure can establish this mismatch.
export function observeAnnexNested({row,source,profile},harness) {
  const {path} = row;
  const spec = validateAnnexNested(row,profile);
  const {ctx,base,fnProto,missing,start} = setup(row,spec,source,harness);
  const HarnessError = ctx.Test262Error;
  const proto = HarnessError.prototype;
  const expected = "Expected SameValue(«2», «1») to be true";
  const plain = setup(row,spec,source,harness);
  assert.notEqual(plain.ctx.Test262Error,HarnessError,path);
  assert.throws(plain.start,error => Object.getPrototypeOf(error) === plain.ctx.Test262Error.prototype &&
    error.constructor === plain.ctx.Test262Error && error.message === expected,path);
  let calls = 0;
  let caught;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],2,path);
      assert.equal(args[1],1,path);
      try { return Reflect.apply(fn,self,args); }
      catch (error) { caught = error; throw error; }
    }
  });
  let failed = false;
  try { start(); }
  catch (error) {
    if (typeof error !== "object" || error === null || error !== caught ||
        Object.getPrototypeOf(error) !== proto || error.constructor !== HarnessError ||
        Object.getOwnPropertyDescriptor(error,"message")?.value !== expected) throw error;
    failed = true;
  }
  assert.equal(failed,true,path);
  assert.equal(calls,1,path);
  callable(ctx,path,"g",fnProto,base);
  missing("a");
  missing("x");
  missing("f");
  return 1;
}

// Both Scripts complete normally with zero harness calls. The additional
// global name is an observation beyond their assertions.
export function observeAnnexDuplicate(selection,harness) {
  if (!selection.length) return 0;
  assert.equal(selection.length,annexDuplicate.paths.length);
  const seen = new Set();
  for (const {row,source} of selection) {
    const {path} = row;
    const spec = validateAnnexDuplicate(row);
    assert.ok(!seen.has(path),path);
    const {ctx,base,fnProto,read,missing,start} = setup(row,spec,source,harness);
    const clean = noFailure(ctx,path);
    const probes = literalProbes(ctx,path);
    const result = start();
    probes.finish(0);
    clean();
    missing("g");
    missing("f");
    if (spec.kind === "duplicates") {
      const fn = callable(ctx,path,"a",fnProto,base);
      assert.equal(result,fn,path);
      assert.equal(read("a"),fn,path);
      missing("x");
    } else {
      assert.equal(spec.kind,"duplicateSwitch",path);
      assert.equal(result,undefined,path);
      expectData(path,ctx,"a",undefined,true,true,false);
      assert.equal("x" in ctx,false,path);
      assert.equal(read("x"),undefined,path);
      assert.equal(read("a"),undefined,path);
    }
    seen.add(path);
  }
  return seen.size;
}
