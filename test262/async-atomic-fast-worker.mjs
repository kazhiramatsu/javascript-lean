import assert from "node:assert/strict";
import { Script } from "node:vm";

// The auxiliary realm queues a marker just before invocation. A marker
// schedules its successor behind the currently pending Await resume.
// This leaves the producer's order intact. The ordinary run adds no jobs.
const attach=new Script(`(invoke,snapshot,count,inspect) => {
  let n=0;
  const state={count:0,failed:false};
  function marker() {
    snapshot();
    if (++n<count) Promise.resolve().then(marker);
  }
  globalThis.dispatch=()=>{
    if (inspect) Promise.resolve().then(marker);
    const result=invoke();
    if (Object.getPrototypeOf(result)!==Promise.prototype) throw new Error("missing callback promise");
    if (inspect) result.then(v=>{state.count++; state.value=v;},()=>{state.failed=true;});
    return state;
  };
}`,{filename:"async-atomic-fast-worker-observation.js"});

export function dispatchFast(path,ctx,limits,invoke,plan,log,events) {
  const points=[];
  const sample=()=>points.push([log.steps.length,events.length]);
  attach.runInContext(ctx,limits)(invoke,sample,plan.paused,log!==null);
  const state=new Script("dispatch()",{filename:"async-atomic-fast-dispatch.js"})
    .runInContext(ctx,limits);
  if (log!==null) {
    assert.equal(state.failed,false,path);
    assert.equal(state.count,1,path);
    assert.equal(state.value,undefined,path);
    assert.deepEqual(points,Array.from({length:plan.paused},(_,i)=>[i+2,i]),path);
  }
}

export function verifyFastWorker(path,log,plan,events,view) {
  const {kind,reports,one,zero}=plan;
  const {steps,hooks,ops}=log;
  assert.equal(steps.length,reports.length+1,path);
  assert.equal(steps[0].method,"add",path);
  assert.deepEqual([...steps[0].args].slice(1),[1,one],path);
  assert.deepEqual([steps[0].before,steps[0].result,steps[0].after],[zero,zero,one],path);
  const seen=new Set(), promises=new Set();
  let next=0;
  function called(object,key,value) {
    const event=hooks[next++];
    assert.ok(event,path);
    assert.equal(event.object,object,path);
    assert.equal(event.receiver,object,path);
    assert.equal(event.key,key,path);
    assert.equal(event.result,value,path);
    assert.equal(Object.hasOwn(event,"caught"),false,path);
    assert.deepEqual([...event.input],key===Symbol.toPrimitive ? ["number"] : [],path);
  }
  for (const step of steps) {
    assert.equal(step.self,ops,path);
    assert.equal(step.args[0],view,path);
  }
  for (const [i,step] of steps.slice(1).entries()) {
    assert.equal(step.method,"waitAsync",path);
    assert.equal(step.args.length,4,path);
    assert.deepEqual([...step.args].slice(1,3),[0,zero],path);
    assert.equal(step.before,zero,path);
    assert.equal(step.after,zero,path);
    assert.equal(Object.hasOwn(step,"caught"),false,path);
    const {result}=step;
    assert.equal(Object.getPrototypeOf(result),log.object,path);
    assert.equal(Object.isExtensible(result),true,path);
    assert.equal(seen.has(result),false,path);
    seen.add(result);
    assert.deepEqual(Reflect.ownKeys(result),["async","value"],path);
    if (plan.expiry) {
      assert.equal(Object.getPrototypeOf(result.value),log.promise,path);
      assert.equal(promises.has(result.value),false,path);
      promises.add(result.value);
      assert.equal(step.reactions.length,1,path);
      assert.equal(step.reactions[0].value,reports[i],path);
      assert.equal(step.reactions[0].index,i+2,path);
    }
    for (const [key,value] of [["async",plan.expiry],["value",plan.expiry ? result.value : reports[i]]]) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(result,key),
        {value,writable:true,enumerable:true,configurable:true},path);
    }
    const timeout=step.args[3],literal=plan.expiry ? true : kind==="flag" ? false : kind==="null" ? null : 0;
    if (i>=3) assert.equal(timeout,steps[i-2].args[3],path);
    if (kind==="negative") {
      assert.equal(timeout,-5,path);
    } else if (i%3===0 && kind!=="objects") {
      assert.equal(timeout,literal,path);
    } else {
      assert.equal(Object.getPrototypeOf(timeout),log.object,path);
      if (i%3===2) {
        assert.deepEqual(Reflect.ownKeys(timeout),[Symbol.toPrimitive],path);
        called(timeout,Symbol.toPrimitive,literal);
      } else if (i%3===1 && kind==="objects") {
        assert.deepEqual(Reflect.ownKeys(timeout),["toString"],path);
        called(timeout,"valueOf",timeout);
        called(timeout,"toString","0");
      } else {
        assert.deepEqual(Reflect.ownKeys(timeout),["valueOf"],path);
        called(timeout,"valueOf",literal);
      }
    }
    assert.equal(events[i].at,i+2,path);
    assert.equal(events[i].value,plan.expiry ? step.reactions[0].value : result.value,path);
  }
  assert.equal(events.length,steps.length,path);
  assert.equal(events.at(-1).at,steps.length,path);
  assert.equal(next,hooks.length,path);
}
