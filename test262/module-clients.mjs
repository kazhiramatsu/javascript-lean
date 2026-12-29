// Five closed module clients. Pin both harness availability and the
// unmodified module sources. No root has a static module request.
import assert from "node:assert/strict";
import { dirname, join } from "node:path";
import { setImmediate } from "node:timers/promises";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";

const known = new Map([
  ["test/harness/asyncHelpers-asyncTest-module.js", {
    profile:"moduleHelper",sha256:"9fcea0085a15117699a5005bd15b51d9fab047502ed79ea1826ed3d038079e5b",
  }],
  ["test/harness/asyncHelpers-asyncTest-without-async-flag-module.js", {
    profile:"moduleNoDone",sha256:"90be4da23fd37cd810addd9971821065442c0b57495060f72c633cb7a76f9af2",
  }],
  ["test/language/module-code/top-level-await/syntax/catch-parameter.js", {
    profile:"moduleCatch",sha256:"df843c026024ba32c790cc7746e8230cf411e3f9959d5f8cb7632b78a5cb0f25",
  }],
  ["test/staging/sm/async-functions/async-function-declaration-in-modules.js", {
    profile:"moduleDeclaration",sha256:"b67fd0b5b12c91cc7937a946b17b5f548cc78a74e912c293d559da35a48f3f87",
  }],
  ["test/staging/sm/expressions/optional-chain-first-expression-module.js", {
    profile:"moduleChain",sha256:"1cd86136f633276b8d37d99fb98bbba45b892dd9b8605d2477a2f0d97b3c0179",
    specifier:"./optional-chain-first-expression-module_FIXTURE.js",
    dependency:"34a7c109aa2bccb52bacaa01481a0a92b9192cab57f51a32ccc6b693d4f7478d",
  }],
]);
const profiles = new Set([...known.values()].map(r => r.profile));
const done = "doneprintHandle.js", helper = "asyncHelpers.js";
const digests = new Map([...scripts,
  [done,"01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add"],
  [helper,"9132aa08e6814bc5b2a573b0ea49f1e20621be1c3ed95e447a2a2407c983ddd5"]]);

export const clientProfile = path => known.get(path)?.profile;
export const isClient = profile => profiles.has(profile);

export function clientMetadata(row,profile,names) {
  const {path} = row, entry = known.get(path);
  assert.ok(entry,path);
  assert.equal(entry.profile,profile,path);
  assert.equal(row.sha256,entry.sha256,path);
  const async = profile === "moduleHelper";
  const features = profile === "moduleCatch" ? ["top-level-await","dynamic-import"] : [];
  const includes = async || profile === "moduleNoDone" ? [helper] : [];
  const flags = async ? ["module","async"] : ["module"];
  const helpers = [...scripts.keys(),...(async ? [done] : []),...includes];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,flags,["module"],features,includes,helpers],path);
  if (names !== undefined) assert.deepEqual(names,entry.specifier ? [entry.specifier] : [],path);
  return entry;
}

export function validateClient({row,profile,source,dependencies},harness) {
  const entry = clientMetadata(row,profile,dependencies.map(d => d.specifier));
  assert.equal(sha256(source),entry.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),digests.get(name),row.path);
  if (entry.specifier) {
    const [dep] = dependencies;
    assert.equal(dep.path,join(dirname(row.path),entry.specifier),row.path);
    assert.equal(dep.sha256,entry.dependency,row.path);
    assert.equal(sha256(dep.source),entry.dependency,row.path);
  }
  return profile;
}

function watchError(ctx,ctor,path) {
  const errors = [];
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctor,path);
    args[1] = new Proxy(args[1],{apply(check,receiver,actual) {
      try { return Reflect.apply(check,receiver,actual); }
      catch (error) { errors.push(error); throw error; }
    }});
    return Reflect.apply(fn,self,args);
  }});
  return count => {
    assert.equal(errors.length,count,path);
    for (const error of errors) {
      assert.equal(error.constructor,ctor,path);
      assert.equal(Object.getPrototypeOf(error),ctor.prototype,path);
    }
    return errors;
  };
}

export function clientAssertions(ctx,{client,path}) {
  if (client === "moduleDeclaration") {
    const values = [];
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
      values.push([...args]);
      return Reflect.apply(fn,self,args);
    }});
    return async () => {
      await setImmediate();
      assert.deepEqual(values,[[true,true],["success","success"]],path);
      assert.ok(!("f" in ctx) && !("AsyncFunction" in ctx),path);
    };
  }
  if (client === "moduleChain") {
    const verify = watchError(ctx,ctx.TypeError,path);
    return async () => {
      await setImmediate();
      const errors = verify(8);
      assert.equal(new Set(errors).size,8,path);
    };
  }
  if (client === "moduleCatch") return () => {
    assert.ok(!("x" in ctx) && !("y" in ctx),path);
  };
  const absent = client === "moduleNoDone";
  assert.equal(typeof ctx.$DONE,absent ? "undefined" : "function",path);
  const errors = absent ? watchError(ctx,ctx.Test262Error,path) : null;
  let entered = 0, calls = 0, result;
  ctx.asyncTest = new Proxy(ctx.asyncTest,{apply(fn,self,args) {
    entered++;
    assert.equal(args.length,1,path);
    args[0] = new Proxy(args[0],{apply(body,receiver,params) {
      calls++;
      assert.equal(params.length,0,path);
      return result = Reflect.apply(body,receiver,params);
    }});
    return Reflect.apply(fn,self,args);
  }});
  return async () => {
    assert.equal(entered,1,path);
    assert.equal(calls,absent ? 0 : 1,path);
    if (absent) {
      const [thrown] = errors(1);
      assert.equal(thrown.message,"asyncTest called without async flag",path);
    } else {
      assert.equal(Object.getPrototypeOf(result),ctx.Promise.prototype,path);
      assert.equal(await result,undefined,path);
    }
  };
}

export function clientResults(test,root,requests,opened,modules,replies,metadata) {
  const {client,path} = test;
  assert.equal(root.status,"evaluated",path);
  assert.deepEqual(root.moduleRequests,[],path);
  assert.deepEqual(Object.keys(root.namespace),[],path);
  if (client !== "moduleChain") {
    assert.equal(modules.size,1,path);
    assert.deepEqual([requests,[...opened],replies,metadata],[[],[],[],[]],path);
    return;
  }
  const specifier = known.get(path).specifier;
  assert.equal(metadata.length,1,path);
  assert.equal(Object.getPrototypeOf(metadata[0]),null,path);
  assert.deepEqual(Reflect.ownKeys(metadata[0]),[],path);
  assert.deepEqual(requests,Array(4).fill(specifier),path);
  assert.deepEqual([...opened],[specifier],path);
  assert.equal(modules.size,2,path);
  const child = modules.get(specifier);
  assert.equal(child.status,"evaluated",path);
  assert.deepEqual(Object.keys(child.namespace),[],path);
  assert.equal(child.namespace.then,undefined,path);
  assert.equal(replies.length,4,path);
  for (const reply of replies) assert.equal(reply,child.namespace,path);
}
