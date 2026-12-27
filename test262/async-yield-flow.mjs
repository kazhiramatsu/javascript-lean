import assert from "node:assert/strict";
import { Script } from "node:vm";

const root = "test/language/expressions/async-generator/";
const checks = new Map([
  ["expression-await-as-yield-operand.js",["a",false,undefined,true]],
  ["expression-await-promise-as-yield-operand.js",["a",false,undefined,true]],
  ["expression-await-thenable-as-yield-operand.js",["a",false,undefined,true]],
  ["expression-yield-as-operand.js",[1,false,undefined,false,undefined,true]],
  ["expression-yield-as-statement.js",[undefined,false,undefined,true,1,false,undefined,true]],
  ["expression-yield-newline.js",[undefined,false,undefined,true]],
  ["expression-yield-star-before-newline.js",[undefined,true]],
  ["yield-thenable-create-resolving-functions-reject.js",[true,1,""]],
  ["yield-thenable-create-resolving-functions-resolve.js",[true,1,""]],
]);

export function yieldFlowFor(path) {
  if (!path.startsWith(root)) return;
  const list = checks.get(path.slice(root.length));
  if (list) return list.length === 3 ? "asyncYieldFlowConstructor" : "asyncYieldFlow";
}

export const yieldFlowProfile = p =>
  p === "asyncYieldFlow" || p === "asyncYieldFlowConstructor";

function expected(path) {
  const key = path.slice(root.length);
  assert.equal(root+key,path,path);
  assert.ok(checks.has(key),path);
  return checks.get(key);
}

export function yieldFlowMetadata(row,profile) {
  const {path} = row;
  const values = expected(path);
  const ctor = values.length === 3;
  const includes = ctor ? ["isConstructor.js"] : [];
  assert.equal(profile,ctor ? "asyncYieldFlowConstructor" : "asyncYieldFlow",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes],
    ["positive",null,["async"],["sloppy","strict"],includes],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js",...includes],path);
  return {ctor,count:values.length};
}

const intrinsic = new Script("Promise",{filename:"yield-flow-promise.js"});

export function monitorYieldFlow(ctx,path,plan) {
  const values = expected(path);
  assert.equal(plan.count,values.length,path);
  assert.equal(plan.ctor,values.length === 3,path);
  const PromiseCtor = intrinsic.runInContext(ctx,{timeout:1000});
  const events = [];
  function hook(owner,key) {
    const fn = owner[key];
    assert.equal(typeof fn,"function",path);
    owner[key] = new Proxy(fn,{
      apply(f,receiver,args) {
        const event = {key,args,ok:false};
        events.push(event);
        event.result = Reflect.apply(f,receiver,args);
        event.ok = true;
        return event.result;
      }
    });
  }
  hook(ctx.assert,"sameValue");
  if (plan.ctor) {
    hook(ctx,"assert");
    hook(ctx,"isConstructor");
  }
  hook(ctx,"$DONE");
  return result => {
    assert.ok(result instanceof PromiseCtor,path);
    if (plan.ctor) {
      const probe = events.shift();
      assert.equal(probe.key,"isConstructor",path);
      assert.equal(probe.ok,true,path);
      assert.equal(probe.result,false,path);
      const [callback] = probe.args;
      assert.equal(typeof callback,"function",path);
      assert.equal(callback.name,"",path);
      assert.equal(callback.length,1,path);
      assert.equal(Object.hasOwn(callback,"prototype"),false,path);
    }
    assert.equal(events.length,values.length+1,path);
    values.forEach((value,i) => {
      const event = events[i];
      const bare = plan.ctor && i === 0;
      assert.equal(event.key,bare ? "assert" : "sameValue",path);
      assert.equal(event.args[0],value,path);
      if (!bare) assert.equal(event.args[1],value,path);
      assert.equal(event.ok,true,path);
      assert.equal(event.result,undefined,path);
    });
    const end = events.at(-1);
    assert.equal(end.key,"$DONE",path);
    assert.equal(end.ok,true,path);
    assert.equal(end.args.length,1,path);
    assert.equal(end.args[0],undefined,path);
  };
}
