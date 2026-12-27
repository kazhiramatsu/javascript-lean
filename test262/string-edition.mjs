// ECMA-262 (2025) and tc39/ecma262#3009 give different results on the
// same program. Require both proofs, and pin one observable engine result.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";

const families = { bigint: "BigInt", boolean: "Boolean", number: "Number", string: "String" };
const methods = {
  match: ["matcher", "match", 3],
  matchAll: ["matchall", "matchAll", 7],
  replace: ["replace", "replace", 1],
  replaceAll: ["replaceall", "replace", 1],
  search: ["search", "search", 1],
  split: ["split", "split", 2],
};
const root = "test/built-ins/String/prototype/";
const entries = new Map();
for (const [method,[test,symbol,assertions]] of Object.entries(methods)) {
  const array = assertions > 1;
  for (const [primitive,constructor] of Object.entries(families)) {
    // That input defines Symbol.match and then calls matchAll. The
    // changed lookup concerns Symbol.matchAll, so both editions agree.
    if (method === "matchAll" && primitive === "boolean") continue;
    const path = root + method + "/cstm-" + test + "-on-" + primitive + "-primitive.js";
    entries.set(path, { method, primitive, constructor, symbol, assertions,
      calls: method === "split" ? 2 : 1, profile: array ? "stringEditionArray" : "stringEdition",
      includes: array ? ["compareArray.js"] : [] });
  }
}

// This set is tied to the Node build in CI. An engine upgrade that
// changes a single protocol operation requires an explicit review.
const usesGetter = new Set(["match","matchAll","replace","replaceAll","search","split"]);
export const stringEdition = profile => profile === "stringEdition" || profile === "stringEditionArray";
export function stringDiagnostic(path) {
  const info = entries.get(path);
  if (!info) return undefined;
  return usesGetter.has(info.method) ? "Test262Error from the Symbol." + info.symbol + " getter (ES2025)"
    : "Normal completion without reading Symbol." + info.symbol + " (TC39 #3009)";
}

export function validateStringEdition(row, profile) {
  const { path } = row;
  const info = entries.get(path);
  assert.ok(info && profile === info.profile,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features],
    ["positive",null,[],["Symbol." + info.symbol]],path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.includes,info.includes,path);
  assert.deepEqual(row.harness,["assert.js","sta.js",...info.includes],path);
  return info;
}

// In a second pristine realm count actual calls and check the receiver.
// The first replay always runs without wrapping any primordials.
function install(ctx, info, path) {
  const { method, symbol, primitive, constructor } = info;
  const owner = ctx[constructor].prototype, key = ctx.Symbol[symbol];
  const seen = { definitions: 0, reads: 0, calls: 0, returns: 0, assertions: 0 };
  assert.ok(!(key in owner),path);
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty, {
    apply(fn,self,[object,k,descriptor]) {
      assert.equal(object,owner,path);
      assert.equal(k,key,path);
      assert.equal(typeof descriptor.get,"function",path);
      seen.definitions++;
      const get = new Proxy(descriptor.get, {
        apply(getter,receiver,args) {
          seen.reads++;
          assert.equal(typeof receiver,primitive,path);
          assert.equal(args.length,0,path);
          return Reflect.apply(getter,receiver,args);
        },
      });
      return Reflect.apply(fn,self,[object,k,{...descriptor,get}]);
    },
  });
  const proto = ctx.String.prototype;
  proto[method] = new Proxy(proto[method], {
    apply(fn,self,args) {
      seen.calls++;
      assert.equal(typeof args[0],primitive,path);
      const answer = Reflect.apply(fn,self,args);
      seen.returns++;
      return answer;
    },
  });
  for (const name of ["sameValue","compareArray"]) {
    if (typeof ctx.assert[name] !== "function") continue;
    ctx.assert[name] = new Proxy(ctx.assert[name], {
      apply(fn,self,args) {
        seen.assertions++;
        return Reflect.apply(fn,self,args);
      },
    });
  }
  return seen;
}

export function validateUnrelated(row) {
  assert.equal(row.path,root + "matchAll/cstm-matchall-on-boolean-primitive.js");
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.modes],
    ["positive",null,["Symbol.matchAll"],[],["sloppy","strict"]],row.path);
  assert.deepEqual(row.includes,["compareArray.js"],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js","compareArray.js"],row.path);
}

// A separate run with counters complements the unmodified Script.
// The test metadata names matchAll, but the getter is actually on match.
export function observeUnrelated(row,source,harness) {
  validateUnrelated(row);
  const info = { symbol: "match", method: "matchAll", primitive: "boolean", constructor: "Boolean" };
  for (const mode of row.modes) {
    const ctx = scriptContext();
    for (const name of row.harness) {
      new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
    }
    const seen = install(ctx,info,row.path);
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    new Script(text,{filename:row.path}).runInContext(ctx,{timeout:1000});
    assert.deepEqual(seen,{ definitions: 1, reads: 0, calls: 1, returns: 1, assertions: 7 },row.path);
  }
}

export function observeStringEdition(cases,harness) {
  let total = 0;
  const problems = [];
  for (const { row,source,profile } of cases) {
    const { path } = row;
    const info = validateStringEdition(row,profile);
    assert.equal(sha256(source),row.sha256,path);
    for (const mode of row.modes) {
      const label = path + " in " + mode;
      const body = (mode === "strict" ? '"use strict";\n' : "") + source;
      const script = new Script(body,{ filename: path });
      let first;
      for (const instrument of [false,true]) {
        const ctx = scriptContext();
        for (const name of row.harness) {
          const helper = harness.get(name);
          assert.equal(typeof helper,"string",name);
          new Script(helper,{filename:name}).runInContext(ctx,{timeout:1000});
        }
        const seen = instrument ? install(ctx,info,path) : null;
        const ErrorClass = ctx.Test262Error;
        let threw = false;
        try { script.runInContext(ctx,{timeout:1000}); }
        catch (error) {
          assert.equal(error?.constructor,ErrorClass,label);
          assert.ok(error instanceof ErrorClass,label);
          assert.equal(error.message,"should not be called",label);
          threw = true;
        }
        if (!instrument) first = threw;
        else {
          assert.equal(threw,first,label);
          assert.deepEqual(seen,threw
            ? { definitions: 1, reads: 1, calls: 1, returns: 0, assertions: 0 }
            : { definitions: 1, reads: 0, calls: info.calls, returns: info.calls, assertions: info.assertions },label);
        }
      }
      if (first !== usesGetter.has(info.method)) problems.push([label,first ? "getter" : "fallback"]);
      total++;
    }
  }
  assert.deepEqual(problems,[],"engine changed the primitive protocol dispatch");
  return total;
}
