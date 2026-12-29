import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { runBlockingWorker } from "./atomic-blocking-channel.mjs";
import { identifyChild, planFor } from "./atomic-signal-meta.mjs";

const limits={timeout:12500};
const install=new Script(`host=>{
  const agent={};
  for (const name of ["receiveBroadcast","monotonicNow","report","leaving"]) {
    agent[name]=(...args)=>host[name](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-signal-worker-install.js"});

// The control worker parks after the visible increment and before
// entering the native wait. No notification is added to the data cell.
const instrument=new Script(`(big,park)=>{
  const prototype=big?BigInt64Array.prototype:Int32Array.prototype;
  const ops=Atomics;
  const log={prototype,events:[]};
  ops.add=new Proxy(ops.add,{
    apply(fn,self,args) {
      if (self!==ops || log.add) throw new Error("worker increment");
      const prior=Reflect.apply(fn,self,args);
      log.add={args,prior};
      log.events.push("add");
      return prior;
    }
  });
  ops.wait=new Proxy(ops.wait,{
    apply(fn,self,args) {
      if (self!==ops || log.wait || !log.add) throw new Error("worker wait");
      log.wait={args};
      log.events.push("wait");
      park();
      const result=Reflect.apply(fn,self,args);
      log.events.push("resume");
      log.wait.result=result;
      return result;
    }
  });
  return log;
}`,{filename:"atomic-signal-worker-probe.js"});

const dispatch=new Script("invoke=>{globalThis.executeWorker=()=>invoke();}");
const enter=new Script("executeWorker()",{filename:"atomic-signal-worker-call.js"});

async function run({receive,pause,write}) {
  const {path,id,mode,code}=workerData;
  const {kind}=identifyChild(path,id,code),plan=planFor(kind);
  const {big,width,bytes,zero,one,clock,timeout}=plan;
  assert.equal(id,0,path);
  assert.ok(["plain","observed","late"].includes(mode),path);
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  const stamps=[],reports=[];
  let action,left=false,entered=false;
  function park() {
    assert.ok(!entered && !left && !reports.length,path);
    if (log) {
      const {add,wait,events,prototype}=log;
      assert.deepEqual([...events],clock?["add","clock","wait"]:["add","wait"],path);
      const view=add.args[0];
      assert.equal(Object.getPrototypeOf(view),prototype,path);
      assert.equal(view.buffer,buffer,path);
      assert.equal(view.byteOffset,0,path);
      assert.equal(view.length,width,path);
      assert.equal(add.prior,zero,path);
      assert.deepEqual([...add.args].slice(1),[1,one],path);
      assert.equal(wait.args[0],view,path);
      assert.deepEqual([...wait.args].slice(1),[kind==="absent"?undefined:0,zero,timeout],path);
      assert.equal(stamps.length,clock?1:0,path);
    }
    entered=true;
    workerData.port.postMessage({op:"entered",data:{mode,id}});
    if (mode==="late") {
      pause();
      throw new Error("control worker unexpectedly released");
    }
  }
  const log=mode==="plain"?null:instrument.runInContext(ctx,limits)(big,park);
  install.runInContext(ctx,limits)({
    receiveBroadcast(callback) {
      assert.equal(arguments.length,1,path);
      assert.equal(typeof callback,"function",path);
      assert.equal(action,undefined,path);
      action=callback;
    },
    monotonicNow() {
      assert.equal(arguments.length,0,path);
      assert.ok(clock && stamps.length<2 && !left && !reports.length,path);
      log?.events.push("clock");
      const t=performance.now();
      assert.ok(Number.isFinite(t) && t>=0,path);
      stamps.push(t);
      return t;
    },
    report(value) {
      assert.equal(arguments.length,1,path);
      assert.ok(entered && !left,path);
      if (clock && !reports.length) {
        assert.equal(stamps.length,2,path);
        assert.ok(stamps[1]>=stamps[0],path);
        assert.equal(value,stamps[1]-stamps[0],path);
        log?.events.push("duration");
      } else {
        assert.equal(reports.length,clock?1:0,path);
        assert.equal(value,"ok","synchronous timeout or non-wake result outside this profile: "+path);
        if (log) assert.equal(value,log.wait.result,path);
        log?.events.push("status");
      }
      const text=String(value);
      reports.push(text);
      write(text);
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.ok(!left && entered,path);
      assert.equal(reports.length,clock?2:1,path);
      log?.events.push("leave");
      left=true;
    }
  });
  assert.equal(new Script(code,{filename:path+"#"+id}).runInContext(ctx,limits),undefined,path);
  assert.equal(typeof action,"function",path);
  const {buffer,id:packet}=await receive();
  assert.equal(packet,0,path);
  assert.ok(buffer instanceof SharedArrayBuffer,path);
  assert.equal(buffer.byteLength,bytes,path);
  if (!log) park();
  dispatch.runInContext(ctx,limits)(()=>Reflect.apply(action,undefined,[buffer,packet]));
  assert.equal(enter.runInContext(ctx,limits),undefined,path);
  assert.ok(left && entered,path);
  if (log) assert.deepEqual([...log.events],
    clock?["add","clock","wait","resume","clock","duration","status","leave"]:
    ["add","wait","resume","status","leave"],path);
  return {reports,left,stamps};
}

try { await runBlockingWorker(workerData,run); }
finally { parentPort.close(); }
