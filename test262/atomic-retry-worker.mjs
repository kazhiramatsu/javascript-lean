import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { runBlockingWorker } from "./atomic-blocking-channel.mjs";
import { identifyChild, planFor } from "./atomic-retry-meta.mjs";

const limits={timeout:12500};
const install=new Script(`host=>{
  const agent={};
  for (const name of ["receiveBroadcast","report","leaving"]) {
    agent[name]=(...args)=>host[name](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-retry-worker-install.js"});

const probe=new Script(`(big,pause)=>{
  const events=[],ops=Atomics;
  const proto=big?BigInt64Array.prototype:Int32Array.prototype;
  for (const key of ["add","wait"]) {
    ops[key]=new Proxy(ops[key],{
      apply(fn,self,args) {
        const result=Reflect.apply(fn,self,args);
        events.push({key,self,args,result});
        if (key==="add" && pause) pause();
        return result;
      }
    });
  }
  return {ops,events,proto};
}`,{filename:"atomic-retry-worker-probe.js"});

const dispatch=new Script("invoke=>{globalThis.executeWorker=()=>invoke();}");
const enter=new Script("executeWorker()",{filename:"atomic-retry-worker-call.js"});

async function run({receive,pause,write}) {
  const {path,id,mode,code}=workerData;
  const spec=identifyChild(path,id,code),plan=planFor(spec.kind);
  const {big,idle,split,width,bytes,running,zero,one}=plan;
  assert.equal(spec.child.length,plan.agents,path);
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  const log=mode==="plain"?null:probe.runInContext(ctx,limits)(
    big,mode==="stagger"?pause:null);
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
      assert.equal(left,false,path);
      assert.equal(reports,0,path);
      assert.equal(idle,false,path);
      assert.equal(value,"ok",path);
      if (log) assert.equal(log.events.length,2,path);
      reports++;
      write(String(value));
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.equal(left,false,path);
      assert.equal(reports,idle?0:1,path);
      if (log) assert.equal(log.events.length,idle?1:2,path);
      left=true;
    }
  });
  assert.equal(new Script(code,{filename:path+"#"+id}).runInContext(ctx,limits),undefined,path);
  assert.equal(typeof action,"function",path);
  const packet=await receive();
  const {buffer}=packet;
  assert.equal(packet.id,0,path);
  assert.ok(buffer instanceof SharedArrayBuffer,path);
  assert.equal(buffer.byteLength,bytes,path);
  dispatch.runInContext(ctx,limits)(()=>Reflect.apply(action,undefined,[buffer,packet.id]));
  assert.equal(enter.runInContext(ctx,limits),undefined,path);
  assert.equal(left,true,path);
  if (!log) return null;
  const [increment,wait]=log.events;
  const view=increment.args[0];
  assert.equal(view.buffer,buffer,path);
  assert.equal(Object.getPrototypeOf(view),log.proto,path);
  assert.equal(view.length,width,path);
  assert.equal(view.byteOffset,0,path);
  assert.equal(increment.key,"add",path);
  assert.equal(increment.self,log.ops,path);
  assert.deepEqual([...increment.args].slice(1),[running,one],path);
  assert.ok(Object.is(increment.result,zero)||(!idle&&Object.is(increment.result,one)),path);
  if (!idle) {
    assert.equal(wait.key,"wait",path);
    assert.equal(wait.self,log.ops,path);
    assert.equal(wait.args[0],view,path);
    const args=split?[id*2,zero,Infinity]:[0,zero];
    assert.deepEqual([...wait.args].slice(1),args,path);
    assert.equal(wait.result,"ok",path);
  }
  return {prior:increment.result,reports};
}

try { await runBlockingWorker(workerData,run); }
finally { parentPort.close(); }
