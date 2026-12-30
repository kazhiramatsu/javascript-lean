import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { bindings, counters, instrument, makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/class/elements/arrow-body-arguments-label.js",{"sha256":"653485e28d375223d109ed09b382f289d07ee4b55ae8176dcc3edaf4d0e831d4","kind":"arrow","probes":3,"profile":"classLabels"}],
  ["test/language/statements/class/static-init-arguments-label.js",{"sha256":"d91ea102c6a3f3b53bb13a5b3a2c4ad8d802a3dbb3ad160cd6481a635f3530ee","kind":"static","probes":3,"profile":"classLabels"}],
  ["test/language/statements/class/static-init-sequence.js",{"sha256":"9a3540cb6e05fa73fe50bb697dfb9e6297df39c2b91d94d5163156abf0b0528c","kind":"sequence","probes":4,"profile":"classLabels"}],
]);

const sequence = ["first field","first block","second field","second block"];
const variables = ["breakCount","continueCount","labelledStatement"];
const body = [[1,1,"break"],[2,2,"continue"],["evaluated","evaluated","labelled expression statement"]];

function pushes(ctx,path) {
  const p = ctx.Array.prototype;
  const native = p.push;
  let index = 0;
  p.push = new Proxy(native,{
    apply(fn,receiver,args) {
      assert.equal(receiver,ctx.sequence,path);
      assert.equal(receiver.length,index,path);
      assert.ok(index < sequence.length,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],sequence[index],path);
      const n = Reflect.apply(fn,receiver,args);
      assert.equal(receiver[index],args[0],path);
      index++;
      assert.equal(n,index,path);
      assert.equal(receiver.length,index,path);
      if (index===sequence.length) p.push = native;
      return n;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(index,sequence.length,path);
    assert.equal(p.push,native,path);
  };
}

function counts(ctx,path) {
  const [b,c,l] = variables;
  const trace = counters(ctx,path,variables,[
    ["set",b,0],["set",c,0],
    ["get",b,0],["set",b,1],
    ["get",c,0],["set",c,1],["get",c,1],["set",c,2],
    ["set",l,"evaluated"],["get",b,1],["get",c,2],["get",l,"evaluated"]
  ]);
  return result => {
    assert.equal(result,undefined,path);
    trace();
    assert.equal("i" in ctx,false,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  const order = spec.kind === "sequence";
  const expected = order ? sequence.map(v=>[v,v]) : body;
  assert.equal(expected.length,spec.probes,path);
  const seen = sameChecks(ctx,path,expected);
  return result => {
    seen();
    assert.equal(result,undefined,path);
    const C = new Script("C").runInContext(ctx,{timeout:1000});
    assert.equal(typeof C,"function",path);
    assert.equal(Object.hasOwn(ctx,"C"),false,path);
    assert.equal(Object.hasOwn(ctx,"i"),false,path);
    assert.equal(Object.hasOwn(ctx,"arguments"),false,path);
    assert.equal(Object.hasOwn(C.prototype,"x"),false,path);
    if (order) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(C,"x"),
        {value:3,writable:true,enumerable:true,configurable:true},path);
      assert.equal(Object.getPrototypeOf(ctx.sequence),ctx.Array.prototype,path);
      assert.equal(ctx.sequence.length,4,path);
      sequence.forEach((x,i)=>{
        assert.deepEqual(Object.getOwnPropertyDescriptor(ctx.sequence,i),
          {value:x,writable:true,enumerable:true,configurable:true},path);
      });
    } else {
      assert.equal(Object.hasOwn(C,"x"),false,path);
      bindings(ctx,path,variables,new Map(variables.map((key,i)=>[key,body[i][0]])));
    }
    instrument(row,mode,spec,source,aux => order ? pushes(aux,path) : counts(aux,path));
  };
}

export const classLabels = makeObserver(cases,monitor);

// The pinned runtime rejects LabelIdentifier arguments in these class
// contexts. Check the original parse failure in both modes. A renamed
// label is a diagnostic control only, never passed to Lean or credited.
export const classLabelDifferences = Object.freeze([...cases.keys()].filter(path =>
  cases.get(path).kind !== "sequence").sort());

export function validateClassLabelDifference(row,profile) {
  const spec = cases.get(row.path);
  assert.ok(classLabelDifferences.includes(row.path),row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  const features = spec.kind === "arrow" ? ["class-fields-public","arrow-function"] : ["class-static-block"];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],row.path);
}

export function observeClassLabelDifference(row,source,harness,mode) {
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const prefix = mode === "strict" ? '"use strict";\n' : "";
  assert.throws(() => new Script(prefix + source,{filename:path}),error =>
    error instanceof SyntaxError &&
    error.message === "'arguments' is not allowed in class field initializer or static initialization block" &&
    error.stack.includes("arguments: for (;;)"),path);
  const begin = source.indexOf("---*/") + 5;
  const body = source.slice(begin);
  assert.equal(body.match(/\barguments\b/g)?.length,5,path);
  const control = prefix + source.slice(0,begin) + body.replaceAll(/\barguments\b/g,"loopTarget");
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const name of row.harness)
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  new Script(control,{filename:"class-label-control"}).runInContext(ctx,{timeout:1000});
  assert.deepEqual(variables.map(name => ctx[name]),[1,2,"evaluated"],path);
  return 1;
}
