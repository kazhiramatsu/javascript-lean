import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned } from "./function-checked.mjs";
import { scriptContext } from "./realm.mjs";
import { nestedScripts } from "./global-script-host.mjs";

const cases = new Map([
  [
    "test/language/global-code/script-decl-func-err-non-configurable.js",
    {
      "sha256": "205b0ad0f244c474a6804570e3e5dae00899bb5f2352ce3e7e162341e89cc8be",
      "profile": "globalBridge",
      "fields": true,
      "scripts": [
        "var x; function data1() {}"
      ],
      "notes": [
        "writable, non-enumerable data property"
      ]
    }
  ],
  [
    "test/language/global-code/script-decl-var-collision.js",
    {
      "sha256": "7d4c31f6fb7f804323bae8a2f5fce25e1193a5bd1c5a7c815fea322cec1f2e8a",
      "profile": "globalBridge",
      "fields": false,
      "scripts": [
        "var test262Var;",
        "function test262Var() {}",
        "var x; var test262Let;"
      ],
      "notes": [
        "`var` on `let` binding",
        "no bindings created (script declaring a `var` on a `let` binding)"
      ]
    }
  ]
]);
export const globalBridgeDifferencePaths = Object.freeze([...cases.keys()].sort());
const {verifyEval,requireSource} = pinned(cases,new Map([
  ["globalBridge",{flags:[],modes:["sloppy","strict"]}]
]));

export function validateGlobalBridgeDifference(row,profile) {
  const spec = cases.get(row.path);
  assert.ok(spec && profile === spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],row.path);
  return spec;
}

function fields(ctx,path) {
  const read = k => Object.getOwnPropertyDescriptor(ctx,k);
  for (const [k,writable,enumerable] of [
    ["data1",true,false],["data2",false,true],["data3",false,false]
  ]) assert.deepEqual(read(k),{value:0,writable,enumerable,configurable:false},path);
  const identities = new Set();
  for (const name of ["accessor1","accessor2"]) {
    const d = read(name);
    assert.equal(d.enumerable,true,path);
    assert.equal(d.configurable,false,path);
    for (const f of [d.get,d.set]) {
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),ctx.Function.prototype,path);
      assert.equal(f.length,0,path);
      identities.add(f);
    }
  }
  assert.equal(identities.size,4,path);
  return [...identities];
}

function lexical(ctx,path) {
  const f = ctx.test262Var;
  assert.equal(typeof f,"function",path);
  assert.equal(Object.getPrototypeOf(f),ctx.Function.prototype,path);
  assert.equal(f.name,"test262Var",path);
  assert.equal(f.length,0,path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,"test262Var"),
    {value:f,writable:true,enumerable:true,configurable:false},path);
  for (const k of ["test262Let","test262Const","test262Class"]) assert.equal(k in ctx,false,path);
  return [f];
}

function observe(row,spec,source,harness,mode,instrument) {
  const {path} = row;
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const name of row.harness)
    new Script(harness.get(name),{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  const {Test262Error,SyntaxError,TypeError,ReferenceError} = ctx;
  for (const k of ["x","test262Var","test262Let","test262Class","test262Const",
    "data1","data2","data3","accessor1","accessor2"])
    assert.equal(k in ctx,false,path);
  const inspect = spec.fields ? fields : lexical;
  const report = spec.fields ?
    spec.notes[0]+" Expected a TypeError but got a SyntaxError" :
    spec.notes[1]+" Expected a ReferenceError to be thrown but no exception was thrown at all";
  const leaked = () => assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,"x"),
    {value:undefined,writable:true,enumerable:true,configurable:false},path);
  let caught,previous,original;
  const steps = spec.scripts.map((text,i) => {
    const last = i === spec.scripts.length-1;
    return {
      text,
      failure:last ? SyntaxError : undefined,
      before() {
        assert.equal("x" in ctx,false,path);
        if (last) previous = inspect(ctx,path);
      },
      after(error) {
        if (!last) {
          assert.equal("x" in ctx,false,path);
          if (i === 0) assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,"test262Var"),
            {value:undefined,writable:true,enumerable:true,configurable:false},path);
          return;
        }
        caught = error;
      }
    };
  });
  const done = nestedScripts(ctx,path,steps);
  const calls = [];
  if (instrument) ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      const event = {args:[...args],runs:0};
      calls.push(event);
      const callback = new Proxy(args[1],{
        apply(target,receiver,params) {
          event.runs++;
          try { return Reflect.apply(target,receiver,params); }
          catch (e) { event.thrown = e;throw e; }
        }
      });
      try { return Reflect.apply(fn,self,[args[0],callback,...args.slice(2)]); }
      catch (e) { original = e;throw e; }
    }
  });
  const script = new Script((mode === "strict" ? '"use strict";\n' : "")+source,{filename:path});
  let failure;
  try { script.runInContext(ctx,{timeout:1000}); }
  catch (error) { failure=error; }
  assert.ok(failure && Object.getPrototypeOf(failure) === Test262Error.prototype,path);
  assert.equal(failure.constructor,Test262Error,path);
  assert.equal(failure.message,report,path);
  done();
  assert.equal(Object.getPrototypeOf(caught),SyntaxError.prototype,path);
  assert.equal(caught.constructor,SyntaxError,path);
  assert.notEqual(caught,failure,path);
  leaked();
  assert.deepEqual(inspect(ctx,path),previous,path);
  // A subsequent evaluation must resolve the leaked name to undefined.
  assert.equal(new Script("x").runInContext(ctx,{timeout:1000}),undefined,path);
  if (!spec.fields) {
    const values = new Script("[test262Let,test262Const,test262Class]").runInContext(ctx,{timeout:1000});
    assert.equal(values[0],undefined,path);
    assert.equal(values[1],null,path);
    assert.equal(typeof values[2],"function",path);
    assert.equal(values[2].name,"test262Class",path);
  }
  if (!instrument) return;
  assert.equal(original,failure,path);
  const expected = spec.fields ? [TypeError] : [SyntaxError,ReferenceError];
  assert.equal(calls.length,expected.length,path);
  for (const [i,cls] of expected.entries()) {
    const {args,runs,thrown} = calls[i];
    assert.equal(args.length,3,path);
    assert.equal(args[0],cls,path);
    assert.equal(typeof args[1],"function",path);
    assert.equal(args[2],spec.notes[i],path);
    assert.equal(runs,1,path);
    assert.equal(thrown,i === 0 ? caught : undefined,path);
  }
}

export function observeGlobalBridgeDifference(row,source,harness,mode) {
  const spec = validateGlobalBridgeDifference(row,"globalBridge");
  assert.ok(row.modes.includes(mode),row.path);
  assert.equal(verifyEval(row,spec.profile,harness),false,row.path);
  requireSource(row,spec,source);
  observe(row,spec,source,harness,mode,false);
  observe(row,spec,source,harness,mode,true);
  return 1;
}
