import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { runBlockingWorker } from "./atomic-blocking-channel.mjs";
import { identifyChild, planFor } from "./atomic-timeout-meta.mjs";
import { limits, requireBlocking } from "./atomic-suspend-probe.mjs";

const install=new Script(`host=>{
  const agent={};
  for (const method of ["receiveBroadcast","report","leaving"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-timeout-worker-host.js"});

const probes=new Script(`pause=>{
  const ops=Atomics;
  const log={proto:Int32Array.prototype};
  const apply=Reflect.apply;
  for (const name of ["add","wait"]) {
    ops[name]=new Proxy(ops[name],{
      apply(fn,self,args) {
        if (self!==ops || log[name] || (name==="wait")!==!!log.add) {
          throw Error("invalid worker order");
        }
        // Hold an auxiliary trial after the ready increment and before
        // joining the wait queue. Never notify or replace a data waiter.
        if (name==="wait" && pause) pause();
        const result=apply(fn,self,args);
        log[name]={args,result};
        return result;
      }
    });
  }
  return log;
}`,{filename:"atomic-timeout-worker-probe.js"});
const enter=new Script("invoke=>{globalThis.invokeWorker=()=>invoke();}");
const call=new Script("invokeWorker()",{filename:"atomic-timeout-worker-entry.js"});

async function run({write,receive,pause}) {
  const {path,id,mode,code,port}=workerData;
  const plan=planFor(identifyChild(path,id,code));
  assert.ok(["plain","observed","late"].includes(mode),path);
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  requireBlocking(ctx,path);
  const log=mode==="plain"?null:probes.runInContext(ctx,limits)(mode==="late"?pause:null);
  let callback,left=false,entered=false;
  let status;
  install.runInContext(ctx,limits)({
    receiveBroadcast(cb) {
      assert.equal(arguments.length,1,path);
      assert.equal(typeof cb,"function",path);
      assert.equal(callback,undefined,path);
      assert.equal(entered,false,path);
      callback=cb;
    },
    report(value) {
      assert.equal(arguments.length,1,path);
      assert.ok(entered && !left && status===undefined,path);
      assert.ok(value==="ok" || value==="timed-out",path);
      if (log) assert.equal(value,log.wait.result,path);
      if (mode==="late" || plan.count===0) assert.equal(value,"timed-out",path);
      status=value;
      write(value);
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.ok(entered && !left && status!==undefined,path);
      left=true;
    }
  });
  assert.equal(new Script(code,{filename:path+"#worker"}).runInContext(ctx,limits),undefined,path);
  assert.equal(typeof callback,"function",path);
  const {id:key,buffer}=await receive();
  assert.equal(key,0,path);
  assert.ok(buffer instanceof SharedArrayBuffer,path);
  assert.equal(buffer.byteLength,16,path);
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
    assert.equal(view.byteLength,16,path);
    assert.deepEqual([...log.add.args].slice(1),[1,1],path);
    assert.ok(Number.isInteger(log.add.result) && log.add.result>=0 && log.add.result<plan.agents,path);
    assert.equal(log.wait.args[0],view,path);
    assert.deepEqual([...log.wait.args].slice(1),[0,0,1000],path);
  }
  return {left,status,previous:log?.add.result};
}

try { await runBlockingWorker(workerData,run); }
finally { parentPort.close(); }
