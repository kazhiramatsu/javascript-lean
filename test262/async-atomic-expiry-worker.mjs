import assert from "node:assert/strict";
import { Script } from "node:vm";
import { performance } from "node:perf_hooks";
import { setImmediate } from "node:timers/promises";

// A wait promise is registered before the callback yields. The host
// must continue servicing the worker event loop, including foreground
// timeout jobs. Promise reactions use this VM's own microtask queue.
const attach=new Script(`(invoke,inspect)=>{
  globalThis.dispatch=()=>{
    const state={count:0,failed:false};
    const promise=invoke();
    if (Object.getPrototypeOf(promise)!==Promise.prototype) {
      throw new Error("missing expiry callback promise");
    }
    if (inspect) promise.then(
      value=>{state.count++;state.value=value;},
      ()=>{state.failed=true;}
    );
    return state;
  };
}`,{filename:"async-atomic-expiry-dispatch.js"});

const checkpoint=new Script("",{filename:"async-atomic-expiry-checkpoint.js"});

export async function dispatchExpiry(path,ctx,limits,invoke,log,events,left) {
  attach.runInContext(ctx,limits)(invoke,log!==null);
  const result=new Script("dispatch()",{filename:path+"#receive"})
    .runInContext(ctx,limits);
  assert.equal(events.length,0,path);
  if (log!==null) {
    assert.equal(log.steps.length,2,path);
    assert.equal(log.steps[1].reactions.length,0,path);
    assert.equal(result.count,0,path);
  }
  const watchdog=performance.now()+6000;
  while (!left()) {
    if (performance.now()>watchdog) throw new Error("expiry watchdog: "+path);
    await setImmediate();
    checkpoint.runInContext(ctx,limits);
    assert.equal(result.failed,false,path);
  }
  await setImmediate();
  checkpoint.runInContext(ctx,limits);
  if (log!==null) {
    assert.equal(result.count,1,path);
    assert.equal(result.value,undefined,path);
    assert.equal(result.failed,false,path);
  }
}
