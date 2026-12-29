// Observe only the second realm.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { watchUsingTrials,recordUsingThrows,checkUsingThrows } from "./using-throw.mjs";

const scripts = new Map([
  ["test/language/statements/await-using/syntax/await-using-invalid-assignment-next-expression-for.js",["ceae32eaf122ff636ea5104fa3975be40d35d7702029e530a1ee5f30ef04e41e",true,false]],
  ["test/language/statements/await-using/syntax/await-using-invalid-assignment-statement-body-for-of.js",["5a9e595a0efaf3836c193e72fd81c3b7ac254b3b91a58d794870b37d0461b8cf",true,true]],
  ["test/language/statements/using/syntax/using-invalid-assignment-next-expression-for.js",["60750ed765847ec3f0587aa9cae83471016da4e08b8092e59f1bd7036116a937",false,false]],
  ["test/language/statements/using/syntax/using-invalid-assignment-statement-body-for-of.js",["935891fbc83e32a82a00c4160d36620f97dcd4e6d77635fdd392f19b48389bd8",false,true]],
]);

export function usingConstantSite(path) {
  const spec = scripts.get(path);
  if (spec) return spec[1] ? "usingConstantAsync" : "usingConstant";
}

export function usingConstantMetadata(row,profile) {
  assert.equal(usingConstantSite(row.path),profile,row.path);
  assert.ok(scripts.has(row.path),row.path);
  const [digest,async] = scripts.get(row.path);
  assert.equal(row.sha256,digest,row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.features],
    ["positive",null,["sloppy","strict"],["explicit-resource-management"]],row.path);
  assert.deepEqual(row.flags,async ? ["async"] : [],row.path);
  assert.deepEqual(row.includes,async ? ["asyncHelpers.js"] : [],row.path);
  assert.deepEqual(row.harness,async ? ["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"] :
    ["assert.js","sta.js"],row.path);
  return true;
}


const lookup = new Script("({TypeError,Symbol,iterator:Object.getPrototypeOf([][Symbol.iterator]())})");

export function observeUsingError(ctx,path,async,expected) {
  const state = watchUsingTrials(ctx,path,async);
  recordUsingThrows(state,path,async);
  return {state,verify(result) {
    const events = checkUsingThrows(state,result,path,async,1,expected);
    if (async) events.push("done");
    return events;
  }};
}

export function monitorUsingConstant(ctx,path,profile) {
  assert.equal(usingConstantSite(path),profile,path);
  const [,async,iterated] = scripts.get(path);
  const realm = lookup.runInContext(ctx,{timeout:1000});
  const {state,verify} = observeUsingError(ctx,path,async,realm.TypeError);
  const {log} = state;
  ctx.Symbol = new Proxy(realm.Symbol,{get(target,property,receiver) {
    if (property === "dispose") log.push("rhs");
    return Reflect.get(target,property,receiver);
  }});
  // This transparent lookup probe is installed only in the second realm.
  assert.equal("return" in realm.iterator,false,path);
  Object.defineProperty(realm.iterator,"return",{
    configurable:true,get(){
      assert.equal(Object.getPrototypeOf(this),realm.iterator,path);
      log.push("close");
      return undefined;
    }
  });
  return result => {
    const expected = verify(result);
    expected.splice(expected.indexOf("called")+1,0,"rhs");
    if (iterated) expected.splice(expected.indexOf(async ? "rejected" : "thrown"),0,"close");
    assert.deepEqual(log,expected,path);
  };
}
