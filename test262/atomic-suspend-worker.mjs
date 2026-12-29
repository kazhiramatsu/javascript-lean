import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { runBlockingWorker } from "./atomic-blocking-channel.mjs";
import { identifyChild, planFor } from "./atomic-suspend-meta.mjs";

import { limits, requireBlocking, instrument, verify } from "./atomic-suspend-probe.mjs";
const install=new Script(`host=>{
  const agent={};
  for (const name of ["receiveBroadcast","report","leaving"]) {
    agent[name]=(...args)=>host[name](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-suspend-worker-install.js"});

const dispatch=new Script("invoke=>{globalThis.executeWorker=()=>invoke();}");
const enter=new Script("executeWorker()",{filename:"atomic-suspend-worker-call.js"});

async function run({receive,write}) {
  const {path,id,mode,code,port}=workerData;
  const plan=planFor(identifyChild(path,id,code));
  assert.equal(plan.worker,true,path);
  assert.ok(mode==="plain" || mode==="observed",path);
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  requireBlocking(ctx,path);
  const log=mode==="observed"?instrument(ctx,plan):null;
  let action,left=false,reports=0;
  install.runInContext(ctx,limits)({
    receiveBroadcast(callback) {
      assert.equal(arguments.length,1,path);
      assert.equal(typeof callback,"function",path);
      assert.equal(action,undefined,path);
      action=callback;
    },
    report(value) {
      assert.equal(arguments.length,1,path);
      assert.ok(!left && reports<plan.counts,path);
      assert.equal(value,"timed-out",path);
      if (log) {
        assert.equal(log.waits.length,plan.counts,path);
        assert.equal(log.waits[reports].result,value,path);
      }
      reports++;
      write(value);
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.equal(left,false,path);
      assert.equal(reports,plan.counts,path);
      left=true;
    },
  });
  assert.equal(new Script(code,{filename:path+"#"+id}).runInContext(ctx,limits),undefined,path);
  assert.equal(typeof action,"function",path);
  const {id:key,buffer}=await receive();
  assert.equal(key,0,path);
  assert.ok(buffer instanceof SharedArrayBuffer,path);
  assert.equal(buffer.byteLength,plan.bytes,path);
  port.postMessage({op:"entered",data:{id,mode}});
  dispatch.runInContext(ctx,limits)(()=>Reflect.apply(action,undefined,[buffer,key]));
  assert.equal(enter.runInContext(ctx,limits),undefined,path);
  assert.ok(left,path);
  if (log) {
    const view=log.add.args[0];
    assert.equal(view.buffer,buffer,path);
    verify(log,plan,path,ctx,view);
  }
  return {reports,left};
}

try { await runBlockingWorker(workerData,run); }
finally { parentPort.close(); }
