import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256, shadowConfigPath } from "./inventory.mjs";
import { shadowNode, shadowFlag } from "./shadow-runtime.mjs";

// This compares one Test262 expectation. A different host global-this
// object is permitted by §9.3.1 even when the actual global is ordinary.
// The config path is metadata-only and has no child execution branch.
export { shadowConfigPath };
export const shadowConfigProfile = path => path === shadowConfigPath ? "shadowGlobalsConfig" : undefined;
export const shadowOrdinaryPath = "test/built-ins/ShadowRealm/prototype/evaluate/globalthis-ordinary-object.js";
export const shadowOrdinaryProfile = path => path === shadowOrdinaryPath ? "shadowGlobalsOrdinary" : undefined;
const digest = "b13c31d0a5784b1fed20118aef744d26e127582e4b30a882fae69a6e0e9cf9a5";
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);
export const message = "The [[Prototype]] of globalThis is Object.prototype Expected SameValue(«false», «true») to be true";
const flags = [shadowFlag,"--unhandled-rejections=strict"];
const entry = fileURLToPath(import.meta.url);

export function validateShadowOrdinary(row,profile) {
  assert.equal(row.path,shadowOrdinaryPath);
  assert.equal(profile,"shadowGlobalsOrdinary");
  assert.equal(row.sha256,digest);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["ShadowRealm"],[],[...helpers.keys()]]);
}

function validate({row,profile,source,scripts}) {
  validateShadowOrdinary(row,profile);
  assert.equal(typeof source,"string");
  assert.equal(sha256(source),digest);
  assert.deepEqual(Object.keys(scripts),[...helpers.keys()]);
  for (const [name,hash] of helpers) {
    assert.equal(typeof scripts[name],"string",name);
    assert.equal(sha256(scripts[name]),hash,name);
  }
}

function fresh(scripts) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  assert.equal(typeof ctx.ShadowRealm,"function");
  for (const name of helpers.keys())
    new Script(scripts[name],{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  return ctx;
}

export function validateShadowConfig(row,profile) {
  assert.equal(row.path,shadowConfigPath);
  assert.equal(profile,"shadowGlobalsConfig");
  assert.equal(row.sha256,"5f4f5c48f98d7d21d33d19de64f450f5eacda6fd43c9b896aa8671c2e0c16051");
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["ShadowRealm","Array.prototype.includes"],[],[...helpers.keys()]]);
}

function mismatch(ctx,script) {
  const T = ctx.Test262Error;
  let failure;
  try { script.runInContext(ctx,{timeout:1000}); }
  catch (e) { failure = e; }
  assert.ok(failure,"the original prototype assertion must fail");
  assert.equal(Object.getPrototypeOf(failure),T.prototype);
  assert.equal(failure.constructor,T);
  assert.equal(failure.message,message);
  return failure;
}

function inspect(ctx,script) {
  const proto = ctx.ShadowRealm.prototype;
  const events = [];
  let object,escaped;
  proto.evaluate = new Proxy(proto.evaluate,{
    apply(target,receiver,args) {
      assert.equal(args.length,1);
      assert.equal(args[0],"Object.getPrototypeOf(globalThis) === Object.prototype");
      object = receiver;
      const value = Reflect.apply(target,receiver,args);
      events.push("evaluate");
      assert.equal(value,false);
      return value;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(target,receiver,args) {
      assert.equal(args.length,3);
      if (!events.length) {
        assert.equal(args[0],"function");
        assert.equal(args[1],"function");
        events.push("feature");
      } else {
        assert.equal(args[0],false);
        assert.equal(args[1],true);
        assert.equal(args[2],"The [[Prototype]] of globalThis is Object.prototype");
        events.push("prototype");
      }
      try { return Reflect.apply(target,receiver,args); }
      catch (e) { escaped = e; throw e; }
    },
  });
  assert.equal(mismatch(ctx,script),escaped);
  assert.equal(object,new Script("r").runInContext(ctx,{timeout:1000}));
  assert.equal(Object.getPrototypeOf(object),proto);
  assert.deepEqual(events,["feature","evaluate","prototype"]);
}

export function observeShadowOrdinary({row,source,profile},harness) {
  validateShadowOrdinary(row,profile);
  const scripts = Object.fromEntries(row.harness.map(n=>[n,harness.get(n)]));
  const input = {row,profile,source,scripts};
  validate(input);
  assert.equal(process.version,shadowNode);
  assert.equal(typeof globalThis.ShadowRealm,"undefined");
  const out = JSON.parse(execFileSync(process.execPath,[...flags,entry],{
    input:JSON.stringify(input),stdio:"pipe",encoding:"utf8",timeout:12000,
    env:{...process.env,NODE_OPTIONS:""},
  }));
  assert.deepEqual(out,{profile,digest,modes:row.modes,tag:"Test262Error",message});
  return row.modes.length;
}

if (process.argv[1] === entry) {
  assert.equal(process.version,shadowNode);
  assert.deepEqual(process.execArgv,flags);
  const input = JSON.parse(readFileSync(0,"utf8"));
  validate(input);
  const {row,profile,source,scripts} = input;
  const modes = [];
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "")+source;
    const plain = fresh(scripts), traced = fresh(scripts);
    assert.notEqual(plain.ShadowRealm,traced.ShadowRealm);
    assert.notEqual(plain.Test262Error,traced.Test262Error);
    mismatch(plain,new Script(text,{filename:row.path}));
    inspect(traced,new Script(text,{filename:row.path}));
    modes.push(mode);
  }
  console.log(JSON.stringify({profile,digest,modes,tag:"Test262Error",message}));
}
