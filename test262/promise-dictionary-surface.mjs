// ES2025 Promise.try only. No assumption about proposal methods here.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const path = "test/built-ins/Promise/try/prop-desc.js";
const sha = "7802d5195ccedd2382aef0a9e8e9db9da4c903ccac795b26c33ecf3ee63eb4bb";

export function promiseDictionarySurfaceTryMetadata(row,profile) {
  assert.equal(profile,"promiseDictionarySurfaceTry",row.path);
  assert.equal(row.path,path);
  assert.equal(row.sha256,sha,path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features],
    ["positive",null,["sloppy","strict"],[],["promise-try"]],path);
  assert.deepEqual(row.includes,["propertyHelper.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","propertyHelper.js"],path);
}

export function monitorPromiseDictionarySurfaceTry(ctx,label) {
  const promise = new Script("Promise").runInContext(ctx,{timeout:1000});
  const method = promise.try;
  assert.equal(typeof method,"function",label);
  assert.deepEqual(Object.getOwnPropertyDescriptor(promise,"try"),
    {value:method,writable:true,enumerable:false,configurable:true},label);
  let count = 0;
  ctx.verifyProperty = new Proxy(ctx.verifyProperty,{apply(fn,receiver,args) {
    assert.equal(++count,1,label);
    assert.equal(args.length,3,label);
    assert.equal(args[0],promise,label);
    assert.equal(args[1],"try",label);
    assert.deepEqual(Reflect.ownKeys(args[2]),
      ["value","writable","enumerable","configurable"],label);
    assert.deepEqual({...args[2]},
      {value:method,writable:true,enumerable:false,configurable:true},label);
    return Reflect.apply(fn,receiver,args);
  }});
  return result => {
    assert.equal(result,true,label);
    assert.equal(count,1,label);
    assert.equal(Object.hasOwn(promise,"try"),false,label);
  };
}
