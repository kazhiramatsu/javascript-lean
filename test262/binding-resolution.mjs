// Compare the original Scripts first. Isolated controls inspect the point
// at which a write switches its target after deletion inside with.
// ES2025 §§14.3.2.1 and 9.1.1.2.5.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { temporalNode } from "./temporal.mjs";

export const bindingPath = "test/language/statements/variable/binding-resolution.js";
export const typedPath = "test/language/statements/with/set-mutable-binding-binding-deleted-with-typed-array-in-proto-chain-strict-mode.js";
export const bindingMessage = "Expected SameValue(«undefined», «true») to be true";
export const typedMessage = "Expected a ReferenceError but got a TypeError";
const digest = new Map([
  [bindingPath,"9afe8b6819631896698a0552df50d750ddfa6803429ed99c6d8b13b8680cee79"],
  [typedPath,"9d130255780c1b557606655d834e33acd1e8b39f2a67f27665f172f6ba75dd4d"],
]);
const entry = fileURLToPath(import.meta.url);
const fresh = () => scriptContext({ codeGeneration:{ strings:false, wasm:false } });
const timeout = {timeout:1000};

function snapshot(ctx) {
  const property = o => {
    const d = Object.getOwnPropertyDescriptor(o,"test262id");
    if (d === undefined) return null;
    assert.ok("value" in d);
    assert.ok(d.value === undefined || typeof d.value === "boolean");
    return { ...d, value: d.value === undefined ? "undefined" : d.value };
  };
  return { local:property(ctx.obj), global:property(ctx) };
}

function typedState(ctx) {
  assert.equal(Object.getPrototypeOf(ctx.env),ctx.typedArray);
  assert.equal(Object.getPrototypeOf(ctx.typedArray),ctx.Int32Array.prototype);
  assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,"NaN"),
    {value:NaN,writable:false,enumerable:false,configurable:false});
  assert.equal(ctx.typedArray.byteOffset,0);
  assert.equal(ctx.typedArray.byteLength,40);
  assert.equal(ctx.typedArray.buffer.byteLength,40);
  assert.deepEqual(Array.from(ctx.typedArray),Array(10).fill(0));
  return {keys:Reflect.ownKeys(ctx.env),inherited:Reflect.has(ctx.typedArray,"NaN")};
}

function inspectTyped(ctx) {
  const events = [];
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,[kind,callback]) {
      assert.equal(kind,ctx.ReferenceError);
      assert.deepEqual(typedState(ctx),{keys:["NaN"],inherited:false});
      assert.deepEqual(Object.getOwnPropertyDescriptor(ctx.env,"NaN"),
        {value:100,writable:false,enumerable:false,configurable:true});
      const {env,typedArray} = ctx, {buffer} = typedArray;
      const action = new Proxy(callback,{
        apply(f,receiver,args) {
          assert.equal(args.length,0);
          try { return Reflect.apply(f,receiver,args); }
          catch (e) {
            assert.ok(e.constructor === ctx.ReferenceError || e.constructor === ctx.TypeError);
            assert.equal(Object.getPrototypeOf(e),e.constructor.prototype);
            assert.equal(ctx.env,env);
            assert.equal(ctx.typedArray,typedArray);
            assert.equal(typedArray.buffer,buffer);
            events.push(e.constructor.name);
            throw e;
          }
        }
      });
      return Reflect.apply(fn,self,[kind,action]);
    }
  });
  return events;
}

function record({path,source,helpers}) {
  assert.equal(createHash("sha256").update(source).digest("hex"),digest.get(path));
  const script = new Script(source,{filename:path});
  const run = inspect => {
    const ctx = fresh();
    for (const [filename,text] of helpers) new Script(text,{filename}).runInContext(ctx,timeout);
    const events = inspect ? inspectTyped(ctx) : [];
    let message = null;
    try { script.runInContext(ctx,timeout); }
    catch (error) {
      assert.ok(error instanceof ctx.Test262Error && error.constructor === ctx.Test262Error);
      message = error.message;
    }
    return {message,events,...(path === bindingPath ? snapshot(ctx) : typedState(ctx))};
  };
  const raw = run(false);
  if (path === typedPath) return {node:process.version,raw,inspection:run(true)};
  const controls = ["var test262id = false", "test262id = delete obj.test262id",
      "var test262id = delete obj.test262id"].map(action => {
    const ctx = fresh();
    new Script("var test262id, obj = { test262id: 3 }; with (obj) { " + action + " }")
      .runInContext(ctx,timeout);
    return snapshot(ctx);
  });
  return {node:process.version,raw,controls};
}

export function validateBindings(path,results) {
  assert.ok(digest.has(path));
  assert.deepEqual(results.map(x=>x.node),["v25.2.1",temporalNode]);
  const data = (value,configurable) => ({value,writable:true,enumerable:true,configurable});
  const redirected = {local:null,global:data(true,false)};
  for (const {node,...result} of results) {
    if (path === bindingPath) {
      assert.deepEqual(result,{raw:{message:bindingMessage,events:[],...redirected},
        controls:[{local:data(false,true),global:data("undefined",false)},redirected,redirected]},node);
    } else {
      const raw = {message:typedMessage,events:[],keys:[],inherited:false};
      assert.deepEqual(result,{raw,inspection:{...raw,events:["TypeError"]}},node);
    }
  }
  return 1;
}

export function validateBinding(row,profile) {
  const { path } = row;
  assert.ok(digest.has(path));
  assert.equal(profile,path === bindingPath ? "withCapture" : "withTyped",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.modes,row.includes,row.harness,row.sha256],
    ["positive",null,["noStrict"],path === typedPath ? ["TypedArray"] : [],["sloppy"],[],
      ["assert.js","sta.js"],digest.get(path)]);
}

export function observeBinding(row,source,harness) {
  const { path } = row;
  validateBinding(row,path === bindingPath ? "withCapture" : "withTyped");
  const task = {path,source,helpers:row.harness.map(n => [n,harness.get(n)])};
  const runtime = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(runtime && isAbsolute(runtime));
  const second = execFileSync(runtime,[entry],{encoding:"utf8",timeout:15000,input:JSON.stringify(task),
    env:{ ...process.env,NODE_OPTIONS:"",NODE_PATH:"" }});
  const results = [record(task),JSON.parse(second)];
  console.error("Binding comparison",path,JSON.stringify(results));
  return validateBindings(path,results);
}

if (process.argv[1] === entry)
  console.log(JSON.stringify(record(JSON.parse(readFileSync(0,"utf8")))));
