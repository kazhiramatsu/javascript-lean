import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { runBlockingWorker } from "./atomic-blocking-channel.mjs";
import { identifyChild, planFor } from "./atomic-watch-meta.mjs";
import { limits, requireBlocking } from "./atomic-suspend-probe.mjs";

const install=new Script(`host=>{
  const agent={};
  for (const method of ["receiveBroadcast","report","leaving"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-watch-worker-host.js"});

const probes=new Script(`(big,b,late,hold)=>{
  const ops=Atomics;
  const log={proto:big?BigInt64Array.prototype:Int32Array.prototype};
  const apply=Reflect.apply;
  const order=b?["add","wait","load"]:["add","wait"];
  for (const name of ["add","wait","load"]) {
    ops[name]=new Proxy(ops[name],{
      apply(fn,self,args) {
        if (self!==ops || order.shift()!==name) throw Error("worker step");
        if (name==="wait" && late) late();
        if (name==="load" && hold) hold();
        const result=apply(fn,self,args);
        log[name]={args,result};
        return result;
      }
    });
  }
  return log;
}`,{filename:"atomic-watch-worker-probe.js"});
const enter=new Script("invoke=>{globalThis.invokeWorker=()=>invoke();}");
const call=new Script("invokeWorker()",{filename:"atomic-watch-worker-entry.js"});

async function run({write,receive,pause}) {
  const {path,id,mode,code,port}=workerData;
  const plan=planFor(identifyChild(path,id,code));
  assert.ok(["plain","observed","late","beforeStore","afterStore"].includes(mode),path);
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  requireBlocking(ctx,path);
  const b=id===3;
  const {zero,one,big,four,bytes}=plan;
  const log=mode==="plain"?null:probes.runInContext(ctx,limits)(big,b,
    !b && mode==="late"?pause:null,b && mode==="afterStore"?pause:null);
  let callback,left=false,entered=false;
  const reports=[];
  install.runInContext(ctx,limits)({
    receiveBroadcast(cb) {
      assert.equal(arguments.length,1,path);
      assert.equal(typeof cb,"function",path);
      assert.equal(callback,undefined,path);
      assert.equal(entered,false,path);
      callback=cb;
    },
    report(text) {
      assert.equal(arguments.length,1,path);
      assert.ok(entered && !left,path);
      assert.equal(typeof text,"string",path);
      if (!reports.length) {
        assert.equal(text,b?"B timed-out":"A ok",path);
        if (log) {
          assert.equal(log.wait.result,b?"timed-out":"ok",path);
          assert.equal(log.load,undefined,path);
        }
      } else {
        assert.ok(b && reports.length===1,path);
        assert.ok(text==="W timeout before Atomics.notify" || text==="W timeout after Atomics.notify",path);
        if (log) {
          assert.ok(log.load.result===zero || log.load.result===one,path);
          assert.equal(text,log.load.result===one?"W timeout after Atomics.notify":
            "W timeout before Atomics.notify",path);
        }
      }
      reports.push(text);
      write(text);
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.ok(entered && !left && reports.length===(b?2:1),path);
      left=true;
    }
  });
  assert.equal(new Script(code,{filename:path+"#worker"}).runInContext(ctx,limits),undefined,path);
  assert.equal(typeof callback,"function",path);
  const {id:key,buffer}=await receive();
  assert.equal(key,0,path);
  assert.ok(buffer instanceof SharedArrayBuffer,path);
  assert.equal(buffer.byteLength,bytes,path);
  port.postMessage({op:"entered",data:{id,mode}});
  // The shared channel's second rendezvous marks callback entry only.
  // It cannot imply that the engine has registered a data waiter.
  port.postMessage({op:"park",data:{id,phase:"callback"}});
  enter.runInContext(ctx,limits)(()=>Reflect.apply(callback,undefined,[buffer,key]));
  entered=true;
  assert.equal(call.runInContext(ctx,limits),undefined,path);
  assert.ok(left,path);
  if (log) {
    const view=log.add.args[0];
    assert.equal(Object.getPrototypeOf(view),log.proto,path);
    assert.equal(view.buffer,buffer,path);
    assert.equal(view.byteOffset,0,path);
    assert.equal(view.byteLength,bytes,path);
    assert.deepEqual([...log.add.args].slice(1),[2,one],path);
    assert.equal(typeof log.add.result,typeof one,path);
    assert.ok(log.add.result>=zero && log.add.result<four,path);
    assert.equal(log.wait.args[0],view,path);
    assert.deepEqual([...log.wait.args].slice(1),b?[1,zero,1000]:[0,zero],path);
    if (b) {
      assert.equal(log.load.args[0],view,path);
      assert.deepEqual([...log.load.args].slice(1),[3],path);
    }
  }
  return {left,reports,previous:log?.add.result,load:log?.load?.result};
}

try { await runBlockingWorker(workerData,run); }
finally { parentPort.close(); }
