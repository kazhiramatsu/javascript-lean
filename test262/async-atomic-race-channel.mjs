import assert from "node:assert/strict";
import { MessageChannel, Worker, receiveMessageOnPort } from "node:worker_threads";
import { performance } from "node:perf_hooks";
import { identifyChild } from "./async-atomic-race-meta.mjs";

const workerURL=new URL("./async-atomic-race-worker.mjs",import.meta.url);

// Distinct private control cells order the host acknowledgements. They are
// never exposed alongside the real typed array in either Script.
export async function withAgent(path,plan,mode,invoke) {
  assert.ok(["plain","observed","missed"].includes(mode),path);
  const missed=mode==="missed";
  const signal=new Int32Array(new SharedArrayBuffer(4));
  const delay=new Int32Array(new SharedArrayBuffer(4));
  const end=performance.now()+12000;
  const {port1,port2}=new MessageChannel();
  let worker,exited,failure,broadcasted=false,released=false;
  const record={reported:[],polled:[],slept:[],recovery:[],buffer:null};
  function watchdog(where) {
    if (failure) throw failure;
    if (performance.now()>end) throw new Error(path+" watchdog at "+where);
  }
  function take(blocking,where) {
    for (;;) {
      watchdog(where);
      const packet=receiveMessageOnPort(port1);
      if (packet) {
        const message=packet.message;
        if (message.op==="error") throw new Error(path+" worker error: "+message.reason);
        return message;
      }
      if (!blocking) return null;
      Atomics.wait(delay,0,0,1);
    }
  }
  function expect(op) {
    const event=take(true,op);
    assert.equal(event.op,op,path);
    return event;
  }
  const host={
    start(code) {
      assert.equal(arguments.length,1,path);
      assert.equal(worker,undefined,path);
      identifyChild(path,code);
      worker=new Worker(workerURL,{
        workerData:{path,code,mode,signal,port:port2},transferList:[port2],
        execArgv:[],env:{},stdin:false,stdout:false,stderr:false
      });
      exited=new Promise(resolve=>worker.once("exit",resolve));
      worker.on("error",error=>{failure=error;});
      expect("ready");
    },
    broadcast(buffer) {
      assert.equal(arguments.length,1,path);
      assert.ok(worker,path);
      assert.equal(broadcasted,false,path);
      assert.equal(buffer.byteLength,plan.bytes,path);
      record.buffer=buffer;
      port1.postMessage({buffer,id:0});
      expect(missed?"announced":"registered");
      broadcasted=true;
    },
    release(count) {
      assert.equal(missed,true,path);
      assert.equal(broadcasted,true,path);
      assert.equal(released,false,path);
      assert.equal(count,0,path);
      released=true;
      Atomics.store(signal,0,1);
      Atomics.notify(signal,0);
    },
    getReport() {
      assert.equal(arguments.length,0,path);
      assert.equal(broadcasted,true,path);
      assert.equal(missed,false,path);
      const event=take(false,"report");
      if (!event) {
        record.polled.push(null);
        return null;
      }
      assert.equal(event.op,"report",path);
      assert.equal(event.text,"ok",path);
      record.polled.push(event.text);
      record.reported.push(event.text);
      return event.text;
    },
    sleep(ms) {
      assert.equal(ms,100,path);
      record.slept.push(ms);
      watchdog("yield");
      Atomics.wait(delay,0,0,ms);
    },
    watchdog
  };
  try {
    const verify=await invoke(host);
    assert.equal(broadcasted,true,path);
    assert.equal(released,missed,path);
    if (missed) {
      // The parent has already received Test262Error and never attempted
      // to read a report. This extra notification belongs to the probe.
      expect("registered");
      const view=plan.big ? new BigInt64Array(record.buffer) : new Int32Array(record.buffer);
      assert.deepEqual([...view],[plan.zero,plan.one,plan.zero,plan.zero],path);
      assert.equal(Atomics.notify(view,0),1,path);
      record.recovery.push(expect("report").text);
      assert.equal(Atomics.notify(view,0),0,path);
    }
    expect("done");
    let timer;
    try {
      const code=await Promise.race([exited,new Promise((_,reject)=>{
        timer=setTimeout(()=>reject(new Error("missing worker exit: "+path)),3000);
      })]);
      if (failure) throw failure;
      assert.equal(code,0,path);
    } finally {
      clearTimeout(timer);
    }
    assert.equal(receiveMessageOnPort(port1),undefined,path);
    assert.deepEqual(record.reported,missed?[]:["ok"],path);
    assert.deepEqual(record.polled.filter(x=>x!==null),record.reported,path);
    assert.deepEqual(record.recovery,missed?["ok"]:[],path);
    assert.deepEqual(record.slept,[100],path);
    verify(record);
  } finally {
    port1.close();
    port2.close();
    if (worker) await worker.terminate();
  }
}
