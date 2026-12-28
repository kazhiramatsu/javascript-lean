import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { expectData } from "./annex-eval-common.mjs";

export const evalSpreadPath = "test/language/expressions/call/eval-spread.js";
const digest = "00323d72969c804b8093dbe36a8772af23c57d881ca9621f639edf15849af028";
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"]
]);
const mismatch = 'Expected SameValue(«"local"», «1») to be true';

export function validateEvalSpread(row,profile) {
  const {path} = row;
  assert.equal(profile,"evalSpread",path);
  assert.equal(path,evalSpreadPath,path);
  assert.equal(row.sha256,digest,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.deepEqual(row.flags,[],path);
  assert.deepEqual(row.features,["Symbol.iterator"],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.harness,[...helpers.keys()],path);
}

function contextFor(texts,path) {
  const ctx = scriptContext({codeGeneration:{strings:true,wasm:false}});
  for (const [name,source] of texts) {
    new Script(source,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  for (const name of ["elements","nextCount","iter","x"]) assert.equal(name in ctx,false,path);
  return ctx;
}

function observeOne(path,mode,source,texts) {
  const ctx = contextFor(texts,path);
  const HarnessError = ctx.Test262Error;
  const proto = HarnessError.prototype;
  const localEval = ctx.eval;
  const base = ctx.Object.prototype;
  const method = ctx.Function.prototype;
  const observations = [];
  // Preserve the eval intrinsic. Interpose only on the harness assertion,
  // invoke it unchanged and require its exact exception to leave the Script.
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(target,receiver,args) {
      const event = {args:[...args]};
      observations.push(event);
      try { return Reflect.apply(target,receiver,args); }
      catch (error) {
        event.thrown = error;
        throw error;
      }
    }
  });
  const script = new Script((mode==="strict" ? '"use strict";\n' : "")+source,{filename:path});
  let stopped = false;
  try { script.runInContext(ctx,{timeout:1000}); }
  catch (error) {
    if (typeof error !== "object" || error === null ||
        Object.getPrototypeOf(error) !== proto || error.constructor !== HarnessError ||
        error !== observations[0]?.thrown ||
        Object.getOwnPropertyDescriptor(error,"message")?.value !== mismatch) throw error;
    stopped = true;
  }
  assert.equal(stopped,true,path);
  assert.equal(observations.length,1,path);
  const {args} = observations[0];
  assert.equal(args.length,2,path);
  assert.equal(args[0],"local",path);
  assert.equal(args[1],1,path);
  expectData(path,ctx,"eval",localEval,true,false,true);
  expectData(path,ctx,"nextCount",3,true,true,false);
  expectData(path,ctx,"x",1,true,true,false);
  const elements = ctx.elements;
  expectData(path,ctx,"elements",elements,true,true,false);
  assert.equal(Array.isArray(elements),true,path);
  assert.equal(elements.length,2,path);
  assert.equal(elements[0],"x = 1;",path);
  assert.equal(elements[1],"x = 2;",path);
  const iter = ctx.iter;
  expectData(path,ctx,"iter",iter,true,true,false);
  assert.equal(Object.getPrototypeOf(iter),base,path);
  assert.equal(typeof iter[Symbol.iterator],"function",path);
  assert.equal(Object.getPrototypeOf(iter[Symbol.iterator]),method,path);
  expectData(path,iter,Symbol.iterator,iter[Symbol.iterator],true,true,true);
}

// A corrected engine, a different cause, or a partial mode disagreement
// all fail this baseline. No unexpected failure is accepted as evidence.
export function observeEvalSpread({row,source,profile},harness) {
  validateEvalSpread(row,profile);
  const {path} = row;
  assert.equal(sha256(source),digest,path);
  const texts = [...helpers].map(([name,hash])=>{
    const body = harness.get(name);
    assert.equal(typeof body,"string",path);
    assert.equal(sha256(body),hash,path);
    return [name,body];
  });
  for (const mode of row.modes) observeOne(path,mode,source,texts);
  return row.modes.length;
}
