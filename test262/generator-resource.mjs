// Observe the pinned asyncHelpers harness without wrapping user
// functions, the promise constructor or the generator prototype.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const scripts = new Map([
  ["test/language/statements/await-using/initializer-Symbol.asyncDispose-called-at-end-of-asyncgeneratorbody.js",
    "63327b2b36db1b4e2e02c10dcca64bc25f74ec1406a85c32f7c960816c2b0398"],
  ["test/language/statements/await-using/initializer-Symbol.dispose-called-at-end-of-asyncgeneratorbody.js",
    "4e2000120ad8bcae1616395c7e6af5fa448d8cdbd4e860c9554cf01c87d1fc73"],
  ["test/language/statements/using/initializer-disposed-at-end-of-asyncgeneratorbody.js",
    "3807aa21497bf521b338ba227580d571e6b83a58cec734f1c12950a2ca71c5af"],
]);

export function generatorResourceSite(path) {
  if (path === "test/language/statements/using/initializer-disposed-at-end-of-generatorbody.js") return "generatorResource";
  if (scripts.has(path)) return "asyncGeneratorResource";
}

function known(path,profile) {
  assert.equal(profile,"asyncGeneratorResource",path);
  assert.ok(scripts.has(path),path);
  return scripts.get(path);
}

export function generatorResourceMetadata(row,profile) {
  assert.equal(generatorResourceSite(row.path),profile,row.path);
  if (profile === "generatorResource") {
    assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features],
      ["positive",null,[],["sloppy","strict"],["explicit-resource-management"]],row.path);
    assert.deepEqual(row.includes,[],row.path);
    assert.deepEqual(row.harness,["assert.js","sta.js"],row.path);
    return true;
  }
  assert.equal(row.sha256,known(row.path,profile),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features],
    ["positive",null,["async"],["sloppy","strict"],["explicit-resource-management"]],row.path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],row.path);
  return true;
}

const inspect = new Script(`({
  asyncFn:Object.getPrototypeOf(async function(){}),
  dispose:Symbol.dispose, asyncDispose:Symbol.asyncDispose
})`,{filename:"generator-resource-intrinsics.js"});

export function monitorGeneratorResource(ctx,path,profile) {
  known(path,profile);
  const realm = inspect.runInContext(ctx,{timeout:1000});
  assert.equal(typeof realm.dispose,"symbol",path);
  assert.equal(typeof realm.asyncDispose,"symbol",path);
  assert.notEqual(realm.dispose,realm.asyncDispose,path);
  let started = false;
  const trace = [];
  function watch(object,key) {
    const original = object[key];
    assert.equal(typeof original,"function",path);
    object[key] = new Proxy(original,{apply(fn,receiver,args) {
      const entry = {key,args,started};
      trace.push(entry);
      entry.value = Reflect.apply(fn,receiver,args);
      if (key === "asyncTest") started = true;
      return entry.value;
    }});
  }
  watch(ctx,"asyncTest");
  watch(ctx.assert,"sameValue");
  watch(ctx,"$DONE");
  return result => {
    assert.equal(result,undefined,path);
    assert.deepEqual(trace.map(item => item.key),
      ["asyncTest","sameValue","sameValue","sameValue","sameValue","$DONE"],path);
    const [start,...rest] = trace;
    assert.equal(start.started,false,path);
    assert.equal(start.args.length,1,path);
    assert.equal(Object.getPrototypeOf(start.args[0]),realm.asyncFn,path);
    assert.equal(start.value,undefined,path);
    const done = rest.pop();
    assert.equal(done.started,true,path);
    assert.equal(done.args.length,0,path);
    assert.equal(done.value,undefined,path);
    for (const [i,entry] of rest.entries()) {
      assert.equal(entry.started,true,path);
      assert.equal(entry.args.length,3,path);
      assert.equal(entry.args[0],i === 3,path);
      assert.equal(entry.args[1],i === 3,path);
      assert.equal(typeof entry.args[2],"string",path);
      assert.equal(entry.value,undefined,path);
    }
  };
}
