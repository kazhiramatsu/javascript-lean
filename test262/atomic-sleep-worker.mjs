import assert from "node:assert/strict";
import { performance } from "node:perf_hooks";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { runBlockingWorker } from "./atomic-blocking-channel.mjs";
import { identifyChild, planFor } from "./atomic-sleep-meta.mjs";
import { limits, requireBlocking } from "./atomic-suspend-probe.mjs";

const install=new Script(`host=>{
  const agent={};
  for (const method of ["receiveBroadcast","report","leaving","monotonicNow"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-sleep-worker-host.js"});

const probes=new Script(`big=>{
  const ops=Atomics;
  const log={proto:big?BigInt64Array.prototype:Int32Array.prototype};
  for (const name of ["add","wait"]) {
    ops[name]=new Proxy(ops[name],{
      apply(fn,self,args) {
        if (self!==ops || log[name] || (name==="wait")!==!!log.add) {
          throw new Error("worker Atomics order");
        }
        const result=Reflect.apply(fn,self,args);
        log[name]={args,result};
        return result;
      }
    });
  }
  return log;
}`,{filename:"atomic-sleep-worker-probe.js"});
const enter=new Script("invoke=>{globalThis.invokeWorker=()=>invoke();}");
const call=new Script("invokeWorker()",{filename:"atomic-sleep-worker-entry.js"});

async function run({write,receive,pause}) {
  const {path,id,mode,code,port}=workerData;
  const plan=planFor(identifyChild(path,id,code));
  assert.ok(["plain","observed","early"].includes(mode),path);
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  requireBlocking(ctx,path);
  const log=mode==="plain"?null:probes.runInContext(ctx,limits)(plan.big);
  let callback,left=false,entered=false;
  const clocks=[],messages=[];
  install.runInContext(ctx,limits)({
    receiveBroadcast(cb) {
      assert.equal(arguments.length,1,path);
      assert.equal(typeof cb,"function",path);
      assert.equal(callback,undefined,path);
      assert.equal(entered,false,path);
      callback=cb;
    },
    monotonicNow() {
      assert.equal(arguments.length,0,path);
      assert.ok(entered && !left && clocks.length<2,path);
      if (log) {
        assert.ok(log.add,path);
        assert.equal(!!log.wait,clocks.length===1,path);
      }
      // A private scheduling barrier delays only the auxiliary trial.
      // No agent notifies any source waiter from this barrier.
      if (mode==="early" && clocks.length===0) pause();
      const t=performance.now();
      assert.ok(Number.isFinite(t) && t>=(clocks[0]??0),path);
      clocks.push(t);
      return t;
    },
    report(value) {
      assert.equal(arguments.length,1,path);
      assert.ok(entered && !left && messages.length<2,path);
      assert.equal(clocks.length,2,path);
      if (messages.length===0) assert.equal(value,clocks[1]-clocks[0],path);
      else {
        assert.ok(value==="not-equal" || value==="timed-out",path);
        if (plan.value===plan.zero) assert.equal(value,"timed-out",path);
        else if (mode==="early") assert.equal(value,"not-equal",path);
        if (log) assert.equal(value,log.wait.result,path);
      }
      const text=String(value);
      messages.push(text);
      write(text);
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.ok(entered && !left,path);
      assert.equal(messages.length,2,path);
      left=true;
    }
  });
  assert.equal(new Script(code,{filename:path+"#worker"}).runInContext(ctx,limits),undefined,path);
  assert.equal(typeof callback,"function",path);
  const {id:key,buffer}=await receive();
  assert.equal(key,0,path);
  assert.ok(buffer instanceof SharedArrayBuffer,path);
  assert.equal(buffer.byteLength,plan.bytes,path);
  port.postMessage({op:"entered",data:{id,mode}});
  enter.runInContext(ctx,limits)(()=>Reflect.apply(callback,undefined,[buffer,key]));
  entered=true;
  assert.equal(call.runInContext(ctx,limits),undefined,path);
  assert.ok(left,path);
  if (log) {
    const view=log.add.args[0];
    assert.equal(Object.getPrototypeOf(view),log.proto,path);
    assert.equal(view.buffer,buffer,path);
    assert.equal(view.byteOffset,0,path);
    assert.equal(view.byteLength,plan.bytes,path);
    assert.deepEqual([...log.add.args].slice(1),[1,plan.one],path);
    assert.equal(log.add.result,plan.zero,path);
    assert.equal(log.wait.args[0],view,path);
    assert.deepEqual([...log.wait.args].slice(1),[0,plan.zero,200],path);
  }
  return {left,clocks,messages};
}

try { await runBlockingWorker(workerData,run); }
finally { parentPort.close(); }
