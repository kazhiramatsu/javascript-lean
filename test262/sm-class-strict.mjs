import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/strictExecution.js",{"sha256":"273d7cbc745beba0fa654eca12d47412f174a08ae0559d759c757526d2278781","kind":"sites","probes":6,"profile":"smClassStrict"}],
]);

const callbacks = ["","","shouldThrowCPN","shouldThrowCPNExpr",
  "shouldThrowHeritage","shouldThrowHeritageExpr"];

export const smClassStrict = makeObserver(cases, (ctx,{path},mode,spec) => {
  const objects = new Set(), functions = new Set();
  let calls = 0, waiting = false;
  const { Object: O, Function: F } = ctx;
  const finish = observeClassThrows(ctx,path,Array(spec.probes).fill(ctx.TypeError),(fn,i) => {
    assert.equal(waiting,false,path);
    assert.equal(i,calls,path);
    assert.equal(fn.name,callbacks[i],path);
    assert.equal(fn.length,0,path);
    assert.equal(Object.getPrototypeOf(fn),F.prototype,path);
    assert.equal(Object.hasOwn(fn,"prototype"),i >= 2,path);
    if (i >= 2) assert.equal(fn,ctx[callbacks[i]],path);
    assert.ok(!functions.has(fn),path);
    functions.add(fn);
    waiting = true;
  });
  O.preventExtensions = new Proxy(O.preventExtensions,{apply(f,self,args) {
    assert.equal(self,O,path);
    assert.equal(waiting,true,path);
    waiting = false;
    const omitted = calls++ === 1;
    assert.equal(args.length,omitted ? 0 : 1,path);
    if (!omitted) {
      const x = args[0];
      assert.equal(Object.getPrototypeOf(x),O.prototype,path);
      assert.ok(Object.isExtensible(x) && !objects.has(x),path);
      assert.equal(Reflect.ownKeys(x).length,0,path);
      objects.add(x);
    }
    const result = Reflect.apply(f,self,args);
    assert.equal(result,args[0],path);
    if (!omitted) assert.equal(Object.isExtensible(result),false,path);
    return result;
  }});
  return output => {
    finish();
    assert.equal(output,undefined,path);
    assert.equal(waiting,false,path);
    assert.equal(calls,6,path);
    assert.equal(functions.size,6,path);
    assert.equal(objects.size,5,path);
    for (const x of objects) {
      assert.equal(Reflect.ownKeys(x).length,0,path);
      assert.equal(Object.isExtensible(x),false,path);
    }
  };
});
