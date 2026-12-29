import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { performance } from "node:perf_hooks";
import { identifyChild, planFor } from "./atomic-agent-meta.mjs";
import { asyncAtomicAgentFor, identifyChild as identifyAsync, planFor as planAsync } from "./async-atomic-agent-meta.mjs";

import { asyncAtomicFastFor, identifyChild as identifyFast, planFor as planFast } from "./async-atomic-fast-meta.mjs";
import { dispatchExpiry } from "./async-atomic-expiry-worker.mjs";
import { dispatchFast, verifyFastWorker } from "./async-atomic-fast-worker.mjs";

const {path,code,port,inspect}=workerData;
const limits={timeout:1500};
const sleepWord=new Int32Array(new SharedArrayBuffer(4));

function checkView(view,log,plan,buffer) {
  assert.equal(Object.getPrototypeOf(view),plan.big ? log.int64 : log.int32,path);
  assert.equal(view.buffer,buffer,path);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.byteLength,plan.bytes,path);
}

// Only installed in the second realm. These proxies intercept the
// original native calls. The first execution uses the bare intrinsics.
const probe=new Script(`(() => {
  "use strict";
  const steps=[], hooks=[], load=Atomics.load;
  function trap(method) {
    return {
      apply(fn,self,args) {
        const item={method,self,args,before:load(args[0],args[1]===1 ? 1 : 0)};
        steps.push(item);
        const objects=new Set(args.slice(1).filter(x=>typeof x==="object" && x!==null));
        const restore=[];
        for (const object of objects) {
          const methods=Object.hasOwn(object,Symbol.toPrimitive)
            ? [[object,Symbol.toPrimitive]]
            : Object.hasOwn(object,"toString")
              ? [[Object.getPrototypeOf(object),"valueOf"],[object,"toString"]]
              : [[object,"valueOf"]];
          for (const [owner,key] of methods) {
            const previous=owner[key];
            owner[key]=new Proxy(previous,{
              apply(target,receiver,input) {
                const hook={object,receiver,key,input};
                hooks.push(hook);
                try {
                  hook.result=Reflect.apply(target,receiver,input);
                  return hook.result;
                } catch (error) { hook.caught=error; throw error; }
              }
            });
            restore.push(()=>{owner[key]=previous;});
          }
        }
        try {
          item.result=Reflect.apply(fn,self,args);
          if (method==="waitAsync" && item.result.async===true) {
            item.reactions=[];
            item.result.value.then(
              value=>item.reactions.push({value,index:steps.length}),
              error=>item.reactions.push({error}));
          }
          return item.result;
        } catch (error) {
          item.caught=error;
          throw error;
        } finally {
          for (const reset of restore) reset();
          item.after=load(args[0],args[1]===1 ? 1 : 0);
        }
      }
    };
  }
  for (const method of ["add","store","wait","waitAsync"]) {
    Atomics[method]=new Proxy(Atomics[method],trap(method));
  }
  return {ops:Atomics,steps,hooks,int32:Int32Array.prototype,int64:BigInt64Array.prototype,
    type:TypeError.prototype,native:Error.prototype,object:Object.prototype,promise:Promise.prototype};
})()`,{filename:"atomic-agent-child-observation.js"});

function checkTrial(r,i,plan,log) {
  const {kind,zero}=plan, [,index,value,timeout]=r.args;
  assert.equal(r.args.length,4,path);
  if (kind==="fraction") {
    assert.equal(index,0,path);
    assert.equal(value,i===0 ? 44 : 251.4,path);
    assert.equal(timeout,200,path);
    assert.equal(r.caught,undefined,path);
    assert.equal(r.result,"not-equal",path);
    return;
  }
  const error=r.caught, method=i===0 ? "valueOf" : Symbol.toPrimitive;
  assert.ok(error,path);
  assert.equal(Object.hasOwn(r,"result"),false,path);
  assert.equal(Object.getPrototypeOf(error),kind==="poison" ? log.native : log.type,path);
  if (kind==="poison") {
    const hook=log.hooks[i];
    assert.equal(index,0,path);
    assert.equal(value,zero,path);
    assert.equal(hook.object,timeout,path);
    assert.equal(hook.receiver,timeout,path);
    assert.equal(hook.key,method,path);
    assert.deepEqual([...hook.input],i===0 ? [] : ["number"],path);
    assert.equal(hook.caught,error,path);
    assert.equal(error.message,i===0 ? "should not evaluate this code" :
      "passing a poisoned object using @@ToPrimitive",path);
    return;
  }
  const symbol=kind==="index" ? index : kind==="expected" ? value : timeout;
  assert.equal(typeof symbol,"symbol",path);
  assert.equal(symbol.description,String(i+1),path);
  if (kind!=="index") assert.equal(index,0,path);
  if (kind==="index") assert.equal(value,timeout,path);
  if (kind==="deadline") assert.equal(value,zero,path);
  else assert.equal(typeof Object.getOwnPropertyDescriptor(timeout,method)?.value,"function",path);
}

function resultText(step,plan,log) {
  if (!plan.async) return step.result;
  assert.equal(Object.hasOwn(step,"caught"),false,path);
  const result=step.result;
  assert.equal(Object.getPrototypeOf(result),log.object,path);
  assert.deepEqual(Reflect.ownKeys(result),["async","value"],path);
  for (const [key,value] of [["async",false],["value","not-equal"]]) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(result,key),
      {value,writable:true,enumerable:true,configurable:true},path);
  }
  assert.equal(Object.isExtensible(result),true,path);
  return result.value;
}

function verifyWorker(log,plan,buffer,events) {
  if (plan.fast) {
    const view=log.steps[0].args[0];
    checkView(view,log,plan,buffer);
    return verifyFastWorker(path,log,plan,events,view);
  }
  const {stored,empty,zero,one,saved,kind,reports}=plan;
  const {steps,hooks,ops}=log;
  assert.equal(steps.length,empty ? 1 : 3,path);
  assert.equal(hooks.length,kind==="poison" ? 2 : 0,path);
  const view=steps[0].args[0];
  checkView(view,log,plan,buffer);
  for (const r of steps) {
    assert.equal(r.self,ops,path);
    assert.equal(r.args[0],view,path);
  }
  const [add,a,b]=steps;
  assert.equal(add.method,"add",path);
  assert.deepEqual([...add.args].slice(1),[1,one],path);
  assert.deepEqual([add.before,add.result,add.after],[zero,zero,one],path);
  // The two non-equal waits report immediately. The throwing trials
  // collect both exceptions before sending either result.
  const inline = stored || kind === "fraction";
  assert.deepEqual(events.map(r=>r.at), empty ? [1] : inline ? [2,3,3] : [3,3,3],path);
  if (empty) return;
  const method=plan.async ? "waitAsync" : "wait";
  assert.equal(b.method,method,path);
  if (stored) {
    assert.equal(a.method,"store",path);
    assert.deepEqual([...a.args].slice(1),[0,saved],path);
    assert.deepEqual([a.before,a.result,a.after],[zero,saved,saved],path);
    assert.deepEqual([...b.args].slice(1),[0,zero],path);
    assert.deepEqual([b.before,resultText(b,plan,log),b.after],[saved,"not-equal",saved],path);
    assert.equal(events[0].value,saved,path);
  } else {
    assert.equal(a.method,method,path);
    for (const [i,r] of [a,b].entries()) {
      assert.deepEqual([r.before,r.after],[zero,zero],path);
      checkTrial(r,i,plan,log);
    }
    if (kind!=="fraction") assert.notEqual(a.caught,b.caught,path);
    if (kind!=="fraction" && kind!=="deadline") assert.notEqual(a.args[3],b.args[3],path);
  }
  assert.deepEqual(events.slice(0,-1).map(e=>String(e.value)),reports,path);
}

function nextBroadcast() {
  return new Promise((resolve,reject)=>{
    const timeout=setTimeout(()=>reject(new Error("broadcast watchdog: "+path)),6000);
    port.once("message",message=>{clearTimeout(timeout);resolve(message);});
  });
}

async function run() {
  const plan=asyncAtomicFastFor(path) !== undefined
    ? planFast(identifyFast(path,code).kind)
    : asyncAtomicAgentFor(path) === "asyncAtomicAgent"
    ? planAsync(identifyAsync(path,code).kind) : planFor(identifyChild(path,code).kind);
  const ctx=createContext({},{
    codeGeneration:{strings:false,wasm:false},microtaskMode:"afterEvaluate"
  });
  const events=[];
  let action,left=false;
  const log=inspect ? probe.runInContext(ctx,limits) : null;
  const agent={
    receiveBroadcast(callback) {
      assert.equal(arguments.length,1,path);
      assert.equal(action,undefined,path);
      assert.equal(typeof callback,"function",path);
      action=callback;
    },
    report(value) {
      assert.equal(arguments.length,1,path);
      assert.equal(left,false,path);
      assert.ok(events.length<plan.reports.length,path);
      const text=String(value);
      assert.equal(text,plan.reports[events.length],path);
      events.push({at:log?.steps.length,value});
      port.postMessage({op:"report",text});
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.equal(left,false,path);
      assert.equal(events.length,plan.reports.length,path);
      left=true;
      events.push({at:log?.steps.length});
    },
    sleep(n) {
      assert.ok(Number.isFinite(n)&&n>=0&&n<=100,path);
      Atomics.wait(sleepWord,0,0,n);
    },
    monotonicNow() { return performance.now(); }
  };
  const install=new Script(`host => {
    const agent={};
    for (const method of ["receiveBroadcast","report","leaving","sleep","monotonicNow"]) {
      agent[method]=(...args)=>host[method](...args);
    }
    globalThis.$262={agent};
  }`,{filename:"atomic-agent-child-install.js"});
  install.runInContext(ctx,limits)(agent);
  const source=new Script(code,{filename:path+"#agent"});
  assert.equal(source.runInContext(ctx,limits),undefined,path);
  assert.equal(typeof action,"function",path);
  const input=nextBroadcast();
  port.postMessage({op:"ready"});
  const {buffer,id}=await input;
  assert.ok(buffer instanceof SharedArrayBuffer,path);
  assert.equal(buffer.byteLength,plan.bytes,path);
  assert.equal(id,0,path);
  port.postMessage({op:"received"});
  const invoke=()=>Reflect.apply(action,undefined,[buffer,id]);
  if (plan.expiry) {
    await dispatchExpiry(path,ctx,limits,invoke,log,events,()=>left);
  } else if (plan.fast) {
    dispatchFast(path,ctx,limits,invoke,plan,log,events);
  } else {
    const bind=new Script('fn=>{globalThis.dispatch=()=>fn();}');
    bind.runInContext(ctx,limits)(invoke);
    const done=new Script("dispatch()",{filename:"atomic-agent-child-dispatch.js"});
    assert.equal(done.runInContext(ctx,limits),undefined,path);
  }
  assert.equal(left,true,path);
  if (inspect) verifyWorker(log,plan,buffer,events);
  port.postMessage({op:"done"});
}

try {
  await run();
} catch (error) {
  port.postMessage({op:"error",reason:error.stack||String(error)});
  process.exitCode=1;
} finally {
  port.close();
  parentPort.close();
}
