import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { performance } from "node:perf_hooks";
import { setImmediate, setTimeout as delay } from "node:timers/promises";
import { identifyChild, planFor } from "./async-atomic-wake-meta.mjs";

const {path,code,mode,signal,port}=workerData;
const early=mode==="early";
const limits={timeout:8000};
const install=new Script(`host => {
  const agent={};
  for (const key of ["receiveBroadcast","monotonicNow","report","leaving"]) {
    agent[key]=(...args)=>host[key](...args);
  }
  globalThis.$262={agent};
}`,{filename:"wake-agent-install.js"});

const probe=new Script(`(big,pause)=>{
  "use strict";
  const log={ops:Atomics,proto:big ? BigInt64Array.prototype : Int32Array.prototype,
    object:Object.prototype,promise:Promise.prototype,calls:[],settled:[],steps:[]};
  for (const key of ["add","waitAsync"]) {
    Atomics[key]=new Proxy(Atomics[key],{
      apply(fn,self,args) {
        const before=[...args[0]];
        const result=Reflect.apply(fn,self,args);
        log.calls.push({key,self,args,result,before,after:[...args[0]]});
        log.steps.push(key);
        if (key==="add") {
          if (pause) pause();
        } else if (result.async) {
          result.value.then(value=>{
            log.settled.push(value);
            log.steps.push("resolved");
          });
        }
        return result;
      }
    });
  }
  return log;
}`,{filename:"wake-agent-probe.js"});

function verify(log,plan,buffer,bypass) {
  const {zero,one,value}=plan;
  const sequence=["add","clock","waitAsync",...(bypass?[]:["resolved"]),"clock",
    "report","report","leaving"];
  assert.deepEqual([...log.steps],sequence,path);
  assert.equal(log.calls.length,2,path);
  const [counter,call]=log.calls;
  const view=counter.args[0];
  assert.equal(view.buffer,buffer,path);
  assert.equal(Object.getPrototypeOf(view),log.proto,path);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.length,4,path);
  assert.equal(counter.self,log.ops,path);
  assert.deepEqual([...counter.args].slice(1),[1,one],path);
  assert.deepEqual([...counter.before],[zero,zero,zero,zero],path);
  assert.deepEqual([...counter.after],[zero,one,zero,zero],path);
  assert.equal(counter.result,zero,path);
  assert.equal(call.self,log.ops,path);
  assert.equal(call.args[0],view,path);
  assert.deepEqual([...call.args].slice(1),[0,zero,200],path);
  for (const data of [call.before,call.after]) {
    assert.deepEqual([...data],[early?value:zero,one,zero,zero],path);
  }
  // A normal parent may itself be interrupted beyond the timeout.
  // Its own postcondition separately checks the final state.
  assert.ok(view[0]===value || (!early && view[0]===zero),path);
  assert.deepEqual([...view].slice(1),[one,zero,zero],path);
  const result=call.result;
  assert.equal(Object.getPrototypeOf(result),log.object,path);
  assert.deepEqual(Reflect.ownKeys(result),["async","value"],path);
  assert.equal(result.async,!bypass,path);
  if (bypass) assert.equal(result.value,"not-equal",path);
  else assert.equal(Object.getPrototypeOf(result.value),log.promise,path);
  for (const key of ["async","value"]) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(result,key),
      {value:result[key],writable:true,enumerable:true,configurable:true},path);
  }
  assert.deepEqual([...log.settled],bypass?[]:["timed-out"],path);
}

function nextBroadcast() {
  return new Promise((resolve,reject)=>{
    const timeout=setTimeout(()=>reject(new Error("missing broadcast: "+path)),6000);
    port.once("message",message=>{clearTimeout(timeout);resolve(message);});
  });
}

async function run() {
  const plan=planFor(identifyChild(path,code).kind);
  const ctx=createContext({},{
    codeGeneration:{strings:false,wasm:false},microtaskMode:"afterEvaluate"
  });
  const bypass=early && plan.value!==plan.zero;
  const stamps=[];
  let action,left=false,reports=0;
  const pause=()=>{
    port.postMessage({op:"announced"});
    if (Atomics.wait(signal,0,0,5000)==="timed-out") {
      throw new Error("watchdog before registration: "+path);
    }
    assert.equal(Atomics.load(signal,0),1,path);
  };
  const log=mode==="plain"?null:probe.runInContext(ctx,limits)(plan.big,early?pause:null);
  install.runInContext(ctx,limits)({
    receiveBroadcast(callback) {
      assert.equal(arguments.length,1,path);
      assert.equal(action,undefined,path);
      assert.equal(typeof callback,"function",path);
      action=callback;
    },
    monotonicNow() {
      assert.equal(arguments.length,0,path);
      assert.ok(stamps.length<2,path);
      assert.equal(reports,0,path);
      assert.equal(left,false,path);
      log?.steps.push("clock");
      const now=performance.now();
      stamps.push(now);
      return now;
    },
    report(value) {
      assert.equal(arguments.length,1,path);
      assert.equal(left,false,path);
      assert.equal(stamps.length,2,path);
      assert.ok(stamps[1]>=stamps[0] && stamps[0]>=0,path);
      assert.ok(reports<2,path);
      if (reports===0) {
        assert.equal(value,stamps[1]-stamps[0],path);
        assert.ok(Number.isFinite(value),path);
        assert.equal(Number(String(value)),value,path);
      } else assert.equal(value,bypass?"not-equal":"timed-out",path);
      log?.steps.push("report");
      port.postMessage({op:"report",ticket:reports++,text:String(value)});
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.equal(reports,2,path);
      assert.equal(left,false,path);
      left=true;
      log?.steps.push("leaving");
    }
  });
  assert.equal(new Script(code,{filename:path+"#agent"}).runInContext(ctx,limits),undefined,path);
  assert.equal(typeof action,"function",path);
  const input=nextBroadcast();
  port.postMessage({op:"ready"});
  const {buffer,id}=await input;
  assert.ok(buffer instanceof SharedArrayBuffer,path);
  assert.equal(buffer.byteLength,plan.bytes,path);
  assert.equal(id,0,path);
  const invoke=()=>Reflect.apply(action,undefined,[buffer,id]);
  const dispatch=new Script(`(invoke,inspect)=>{
    globalThis.dispatch=()=>{
      const state={count:0,failed:false};
      const promise=invoke();
      if (Object.getPrototypeOf(promise)!==Promise.prototype) throw new Error("callback");
      if (inspect) promise.then(
        value=>{state.count++;state.value=value;},
        ()=>{state.failed=true;}
      );
      return state;
    };
  }`);
  dispatch.runInContext(ctx,limits)(invoke,log!==null);
  const state=new Script("dispatch()",{filename:path+"#receive"}).runInContext(ctx,limits);
  // The immediate result also crosses an await boundary. Its first
  // continuation may already have run at the dispatch checkpoint.
  if (!bypass) {
    assert.equal(left,false,path);
    assert.equal(reports,0,path);
    if (log) {
      assert.deepEqual([...log.steps],["add","clock","waitAsync"],path);
      assert.equal(log.settled.length,0,path);
      assert.equal(state.count,0,path);
      assert.equal(state.failed,false,path);
    }
  }
  if (!early) port.postMessage({op:"registered"});
  const checkpoint=new Script("");
  const end=performance.now()+9000;
  while (!left) {
    if (performance.now()>end) throw new Error("delivery watchdog: "+path);
    await delay(2);
    checkpoint.runInContext(ctx,limits);
    assert.equal(state.failed,false,path);
  }
  await setImmediate();
  checkpoint.runInContext(ctx,limits);
  if (log) {
    assert.equal(state.count,1,path);
    assert.equal(state.value,undefined,path);
    assert.equal(state.failed,false,path);
    verify(log,plan,buffer,bypass);
  }
  port.postMessage({op:"done",stamps});
}

try { await run(); }
catch (e) {
  port.postMessage({op:"error",reason:String(e.stack??e)});
  process.exitCode=1;
} finally {
  port.close();
  parentPort.close();
}
