// The uninstrumented pass comes first. The proposed side check schedules a
// single Promise reaction at the exact return from asyncTest, in the realm
// that owns its microtask queue. No native promise methods are replaced.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const scripts = new Map([
  ["test/language/statements/await-using/await-using-does-not-imply-await-if-not-evaluated.js",["c584776c080edf95642a953ed9eb21f2293c49c29a3c1045e9f5dcfb8506467e",true]],
  ["test/language/statements/await-using/await-using-implies-await-if-evaluated.js",["08d56857482981aafb731f1f87c807b4a534a1ffdcf6287966aab8372b86b415",false]],
]);

export function usingCheckpointSite(path) {
  if (scripts.has(path)) return "usingCheckpoint";
}

export function usingCheckpointMetadata(row,profile) {
  assert.equal(profile,"usingCheckpoint",row.path);
  assert.ok(scripts.has(row.path),row.path);
  assert.equal(row.sha256,scripts.get(row.path)[0],row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.features],
    ["positive",null,["sloppy","strict"],["explicit-resource-management"]],row.path);
  assert.deepEqual(row.flags,["async"],row.path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],row.path);
  return true;
}

const intrinsics = new Script(`({
  asyncFn:Object.getPrototypeOf(async function(){}),
  schedule(mark) { Promise.resolve().then(() => mark()); }
})`,{filename:"using-checkpoint-intrinsics.js"});

export function monitorUsingCheckpoint(ctx,path,profile) {
  assert.equal(profile,"usingCheckpoint",path);
  assert.ok(scripts.has(path),path);
  const [,early] = scripts.get(path);
  const realm = intrinsics.runInContext(ctx,{timeout:1000});
  const log = [];
  function watch(target,key) {
    const prior = target[key];
    assert.equal(typeof prior,"function",path);
    target[key] = new Proxy(prior,{apply(fn,receiver,args) {
      const event = {key,args};
      log.push(event);
      event.result = Reflect.apply(fn,receiver,args);
      if (key === "asyncTest") {
        log.push({key:"returned"});
        realm.schedule(() => { log.push({key:"marker"}); });
      }
      return event.result;
    }});
  }
  watch(ctx,"asyncTest");
  watch(ctx.assert,"sameValue");
  watch(ctx,"$DONE");
  return result => {
    assert.equal(result,undefined,path);
    const values = early ? [true,true,true] : [true,true,true,false];
    const checks = values.map(()=>"sameValue");
    assert.deepEqual(log.map(event=>event.key),
      ["asyncTest","returned",...(early ? [...checks,"marker"] : ["marker",...checks]),"$DONE"],path);
    const start = log[0], end = log.at(-1);
    assert.equal(start.args.length,1,path);
    assert.equal(Object.getPrototypeOf(start.args[0]),realm.asyncFn,path);
    assert.equal(start.result,undefined,path);
    assert.equal(end.args.length,0,path);
    assert.equal(end.result,undefined,path);
    const samples = log.filter(event => event.key === "sameValue");
    for (const [i,call] of samples.entries()) {
      assert.equal(call.args.length,3,path);
      assert.equal(call.args[0],values[i],path);
      assert.equal(call.args[1],values[i],path);
      assert.equal(typeof call.args[2],"string",path);
      assert.equal(call.result,undefined,path);
    }
  };
}
