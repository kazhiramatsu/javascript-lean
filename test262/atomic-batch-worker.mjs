import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { runBlockingWorker } from "./atomic-blocking-channel.mjs";
import { identifyChild, planFor } from "./atomic-batch-meta.mjs";

const limits={timeout:12500};
const install=new Script(`host=>{
  const agent={};
  for (const name of ["receiveBroadcast","report","leaving"]) {
    agent[name]=(...args)=>host[name](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-batch-worker-install.js"});

const probe=new Script(`(big,entered)=>{
  const events=[],ops=Atomics;
  const proto=big?BigInt64Array.prototype:Int32Array.prototype;
  for (const key of ["add","wait"]) {
    ops[key]=new Proxy(ops[key],{
      apply(fn,self,args) {
        if (key==="wait") entered(events,ops,proto,self,args);
        const result=Reflect.apply(fn,self,args);
        events.push({key,self,args,result});
        return result;
      }
    });
  }
  return events;
}`,{filename:"atomic-batch-worker-probe.js"});

const dispatch=new Script("invoke=>{globalThis.executeWorker=()=>invoke();}");
const enter=new Script("executeWorker()",{filename:"atomic-batch-worker-call.js"});

async function run({receive,pause,write}) {
  const {path,id,mode,code}=workerData;
  const spec=identifyChild(path,id,code),plan=planFor(spec.kind);
  const {big,width,bytes,running,location,zero,one,agents,messages}=plan;
  assert.equal(spec.child.length,agents,path);
  assert.ok(["plain","observed","late"].includes(mode));
  const held=mode==="late" && id===agents-1;
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  let action,left=false,reports=0,checkpointed=false;
  function checkpoint(data) {
    assert.equal(checkpointed,false,path);
    checkpointed=true;
    workerData.port.postMessage({op:"entered",data});
  }
  function beforeWait(events,ops,proto,self,args) {
    assert.equal(events.length,1,path);
    const [increment]=events;
    assert.equal(increment.key,"add",path);
    assert.equal(increment.self,ops,path);
    const [view]=increment.args;
    assert.equal(Object.getPrototypeOf(view),proto,path);
    assert.equal(view.buffer,buffer,path);
    assert.equal(view.length,width,path);
    assert.equal(view.byteOffset,0,path);
    assert.deepEqual([...increment.args].slice(1),[running,one],path);
    assert.equal(self,ops,path);
    assert.equal(args[0],view,path);
    const tail=plan.nan?[NaN]:plan.mixed && id===0?[undefined]:[];
    assert.deepEqual([...args].slice(1),[location,zero,...tail],path);
    checkpoint({held,prior:increment.result});
    if (held) pause();
  }
  const events=mode==="plain"?null:probe.runInContext(ctx,limits)(big,beforeWait);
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
      assert.equal(checkpointed,true,path);
      assert.equal(held,false,path);
      assert.equal(value,messages[id],path);
      if (events) {
        assert.equal(events.length,2,path);
        assert.equal(events[1].key,"wait",path);
        assert.equal(events[1].result,"ok",path);
      }
      reports++;
      write(value);
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.equal(left,false,path);
      assert.equal(reports,1,path);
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
  if (!events) checkpoint({plain:true});
  dispatch.runInContext(ctx,limits)(()=>Reflect.apply(action,undefined,[buffer,packet.id]));
  assert.equal(enter.runInContext(ctx,limits),undefined,path);
  assert.equal(left,true,path);
  return {reports,left};
}

try { await runBlockingWorker(workerData,run); }
finally { parentPort.close(); }
