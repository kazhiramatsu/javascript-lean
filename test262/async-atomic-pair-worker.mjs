import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { performance } from "node:perf_hooks";
import { setImmediate } from "node:timers/promises";
import { identifyChild, planFor } from "./async-atomic-pair-meta.mjs";

const {path,code,mode,signal,port,slot}=workerData;
const missed=mode==="missed" && slot===1;
const limits={timeout:8000};
const install=new Script(`host => {
  const agent={};
  for (const key of ["receiveBroadcast","report","leaving"]) {
    agent[key]=(...args)=>host[key](...args);
  }
  globalThis.$262={agent};
}`,{filename:"pair-agent-install.js"});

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
        } else {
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
}`,{filename:"pair-agent-probe.js"});

function verify(log,plan,buffer) {
  const {zero,one,two,index}=plan;
  assert.deepEqual([...log.steps],["add","waitAsync","resolved","report","leaving"],path);
  assert.equal(log.calls.length,2,path);
  const [counter,call]=log.calls;
  const view=counter.args[0];
  assert.equal(view.buffer,buffer,path);
  assert.equal(Object.getPrototypeOf(view),log.proto,path);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.length,4,path);
  assert.equal(counter.self,log.ops,path);
  assert.deepEqual([...counter.args].slice(1),[1,one],path);
  const observed=counter.before[1];
  assert.deepEqual([...counter.before],[zero,observed,zero,zero],path);
  assert.ok(observed===zero || observed===one,path);
  assert.ok(counter.result===zero || counter.result===one,path);
  if (observed===one) assert.equal(counter.result,one,path);
  assert.equal(call.self,log.ops,path);
  assert.equal(call.args[0],view,path);
  const expected=index?[undefined,zero]:slot===0?[0,zero,undefined]:[0,zero];
  assert.deepEqual([...call.args].slice(1),expected,path);
  let synced=counter.result===one;
  for (const data of [counter.after,call.before,call.after,view]) {
    if (data[1]===two) synced=true;
    assert.deepEqual([...data],[zero,synced?two:one,zero,zero],path);
  }
  assert.equal(synced,true,path);
  const result=call.result;
  assert.equal(Object.getPrototypeOf(result),log.object,path);
  assert.deepEqual(Reflect.ownKeys(result),["async","value"],path);
  assert.equal(result.async,true,path);
  assert.equal(Object.getPrototypeOf(result.value),log.promise,path);
  for (const key of ["async","value"]) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(result,key),
      {value:result[key],writable:true,enumerable:true,configurable:true},path);
  }
  assert.deepEqual([...log.settled],["ok"],path);
}

function nextBroadcast() {
  return new Promise((resolve,reject)=>{
    const timeout=setTimeout(()=>reject(new Error("missing broadcast: "+path)),6000);
    port.once("message",message=>{clearTimeout(timeout);resolve(message);});
  });
}

async function run() {
  const plan=planFor(identifyChild(path,code,slot).kind);
  const ctx=createContext({},{
    codeGeneration:{strings:false,wasm:false},microtaskMode:"afterEvaluate"
  });
  let action,left=false,reports=0;
  const pause=()=>{
    port.postMessage({op:"announced"});
    if (Atomics.wait(signal,0,0,5000)==="timed-out") {
      throw new Error("watchdog before registration: "+path);
    }
    assert.equal(Atomics.load(signal,0),1,path);
  };
  const log=mode==="plain"?null:probe.runInContext(ctx,limits)(plan.big,missed?pause:null);
  install.runInContext(ctx,limits)({
    receiveBroadcast(callback) {
      assert.equal(arguments.length,1,path);
      assert.equal(action,undefined,path);
      assert.equal(typeof callback,"function",path);
      action=callback;
    },
    report(text) {
      assert.equal(arguments.length,1,path);
      assert.equal(reports++,0,path);
      assert.equal(left,false,path);
      assert.equal(text,slot===0?"A ok":"B ok",path);
      log?.steps.push("report");
      const ticket=Atomics.add(signal,1,1);
      port.postMessage({op:"report",ticket,text});
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.equal(reports,1,path);
      assert.equal(left,false,path);
      left=true;
      log?.steps.push("leaving");
    }
  });
  assert.equal(new Script(code,{filename:path+"#agent"+slot}).runInContext(ctx,limits),undefined,path);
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
  assert.equal(left,false,path);
  assert.equal(reports,0,path);
  if (log) {
    assert.deepEqual([...log.steps],["add","waitAsync"],path);
    assert.equal(log.settled.length,0,path);
    assert.equal(state.count,0,path);
    assert.equal(state.failed,false,path);
  }
  // A successful broadcast returns after this point. In the forced miss
  // run the tested notify selected only the other worker.
  port.postMessage({op:"registered",previous:log?.calls[0].result});
  const checkpoint=new Script("");
  const end=performance.now()+9000;
  while (!left) {
    if (performance.now()>end) throw new Error("delivery watchdog: "+path);
    await setImmediate();
    checkpoint.runInContext(ctx,limits);
    assert.equal(state.failed,false,path);
  }
  await setImmediate();
  checkpoint.runInContext(ctx,limits);
  if (log) {
    assert.equal(state.count,1,path);
    assert.equal(state.value,undefined,path);
    assert.equal(state.failed,false,path);
    verify(log,plan,buffer);
  }
  port.postMessage({op:"done"});
}

try { await run(); }
catch (e) {
  port.postMessage({op:"error",reason:String(e.stack??e)});
  process.exitCode=1;
} finally {
  port.close();
  parentPort.close();
}
