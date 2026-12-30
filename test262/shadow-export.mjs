import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { shadowNode, shadowFlag } from "./shadow-runtime.mjs";

// The 2025-02-10 draft checks IsString without converting exportName.
// Node 25.2.1 deps/v8/src/builtins/builtins-shadow-realm-gen.cc:317–322
// instead converts both operands, and propagates the second exception.
export const shadowExportPath = "test/built-ins/ShadowRealm/prototype/importValue/throws-if-exportname-not-string.js";
export const shadowExportProfile = path => path === shadowExportPath ? "shadowExport" : undefined;
const digest = "a5273544caea62281588331df3fed48d9be4102fae386b4f1b24c6eb9b83b92e";
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);
export const message = "Expected a TypeError but got a Test262Error";
const flags = [shadowFlag,"--unhandled-rejections=strict"];
const entry = fileURLToPath(import.meta.url);

export function validateShadowExport(row,profile) {
  assert.equal(row.path,shadowExportPath);
  assert.equal(profile,"shadowExport");
  assert.equal(row.sha256,digest);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["ShadowRealm"],[],[...helpers.keys()]]);
}

function validate({row,profile,source,scripts}) {
  validateShadowExport(row,profile);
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

const read = (ctx,key) => new Script(key).runInContext(ctx,{timeout:1000});
function mismatch(ctx,script) {
  const TestError = ctx.Test262Error;
  let failure;
  try { script.runInContext(ctx,{timeout:1000}); }
  catch (e) { failure = e; }
  assert.ok(failure,"the original assertion must fail");
  assert.equal(Object.getPrototypeOf(failure),TestError.prototype);
  assert.equal(failure.constructor,TestError);
  assert.equal(failure.message,message);
  assert.equal(read(ctx,"count"),1);
  return failure;
}

function inspect(ctx,script) {
  const T = ctx.TypeError, E = ctx.Test262Error;
  const proto = ctx.ShadowRealm.prototype;
  const native = proto.importValue;
  const events = [];
  let thrown,escaped,assertion;
  const phases = [];
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(f,r,args) {
      phases.push("feature");
      assert.equal(args[0],"function");
      assert.equal(args[1],"function");
      return Reflect.apply(f,r,args);
    },
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(f,r,args) {
      assert.equal(args.length,2);
      assert.equal(args[0],T);
      const realm = read(ctx,"r"), name = read(ctx,"exportName");
      assert.equal(Object.getPrototypeOf(realm),proto);
      assert.equal(Object.getPrototypeOf(name),ctx.Object.prototype);
      assert.equal(read(ctx,"count"),0);
      assert.equal(name[ctx.Symbol.toPrimitive],undefined);
      const original = name.toString;
      const recv = new Proxy(original,{
        apply(target,self,values) {
          phases.push("exportName.toString");
          assert.equal(self,name);
          assert.equal(values.length,0);
          assert.equal(read(ctx,"count"),0);
          try { return Reflect.apply(target,self,values); }
          catch (e) {
            thrown = e;
            assert.equal(e.constructor,E);
            assert.equal(e.message,"");
            assert.equal(read(ctx,"count"),1);
            phases.push("throw");
            throw e;
          }
        },
      });
      name.toString = recv;
      proto.importValue = new Proxy(native,{
        apply(target,self,values) {
          phases.push("importValue");
          assert.equal(self,realm);
          assert.equal(values.length,2);
          assert.equal(values[0],"");
          assert.equal(values[1],name);
          try { return Reflect.apply(target,self,values); }
          catch (e) {
            assert.equal(e,thrown);
            phases.push("method");
            throw e;
          }
        },
      });
      const callback = new Proxy(args[1],{
        apply(target,self,values) {
          phases.push("callback");
          assert.equal(values.length,0);
          try { return Reflect.apply(target,self,values); }
          catch (e) {
            escaped = e;
            assert.equal(e,thrown);
            phases.push("escape");
            throw e;
          }
        },
      });
      try { return Reflect.apply(f,r,[T,callback]); }
      catch (e) {
        assertion = e;
        phases.push("mismatch");
        throw e;
      } finally {
        proto.importValue = native;
        name.toString = original;
      }
    },
  });
  const failure = mismatch(ctx,script);
  assert.deepEqual(phases,["feature","callback","importValue","exportName.toString",
    "throw","method","escape","mismatch"]);
  assert.equal(thrown,escaped);
  assert.equal(assertion,failure);
  assert.notEqual(failure,thrown);

  // Both controls stop before a loader could be consulted.
  const sentinel = new E("specifier");
  const specifier = {toString(){ events.push("specifier"); throw sentinel; }};
  const name = {toString(){ events.push("name"); throw new E("later"); }};
  assert.throws(()=>Reflect.apply(native,{},[specifier,name]),e=>e.constructor === T);
  assert.deepEqual(events,[]);
  assert.throws(()=>Reflect.apply(native,read(ctx,"r"),[specifier,name]),e=>e === sentinel);
  assert.deepEqual(events,["specifier"]);
}

export function observeShadowExport({row,source,profile},harness) {
  validateShadowExport(row,profile);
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
