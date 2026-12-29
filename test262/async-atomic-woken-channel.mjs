import assert from "node:assert/strict";
import { MessageChannel, Worker, receiveMessageOnPort } from "node:worker_threads";
import { performance } from "node:perf_hooks";
import { setTimeout as sleep } from "node:timers/promises";
import { identifyChild } from "./async-atomic-woken-meta.mjs";

const workerURL=new URL("./async-atomic-woken-worker.mjs",import.meta.url);

// Distinct private control cells order the host acknowledgements. They are
// never exposed alongside the real typed array in either Script.
export async function withAgent(path,plan,mode,invoke) {
  assert.ok(["plain","observed","early"].includes(mode),path);
  const early=mode==="early";
  const signal=new Int32Array(new SharedArrayBuffer(4));
  const delay=new Int32Array(new SharedArrayBuffer(4));
  const end=performance.now()+22000;
  const {port1,port2}=new MessageChannel();
  let worker,exited,failure,broadcasted=false,released=false;
  const record={reported:[],polled:[],slept:[],unread:[],buffer:null};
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
  async function eventually(op) {
    for (;;) {
      const packet=take(false,op);
      if (packet) {
        assert.equal(packet.op,op,path);
        return packet;
      }
      await sleep(10);
    }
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
      expect(early?"announced":"registered");
      broadcasted=true;
    },
    release(result) {
      assert.equal(early,true,path);
      assert.equal(broadcasted,true,path);
      assert.equal(released,false,path);
      assert.equal(result,0,path);
      released=true;
      Atomics.store(signal,0,1);
    },
    getReport() {
      assert.equal(arguments.length,0,path);
      assert.equal(broadcasted,true,path);
      assert.equal(released,early,path);
      const event=take(false,"report");
      if (!event) {
        record.polled.push(null);
        return null;
      }
      assert.equal(event.op,"report",path);
      assert.equal(event.ticket,record.reported.length,path);
      assert.equal(typeof event.text,"string",path);
      assert.ok(event.text,path);
      assert.ok(record.reported.length<2,path);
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
    assert.equal(released,early,path);
    // Drain only the reports the original handler did not receive.
    // Count failures leave both, lapse failures leave the final one.
    while (record.reported.length+record.unread.length<2) {
      const event=await eventually("report");
      assert.equal(event.ticket,record.reported.length+record.unread.length,path);
      assert.equal(typeof event.text,"string",path);
      assert.ok(event.text,path);
      record.unread.push(event.text);
    }
    const {stamps}=await eventually("done");
    assert.equal(stamps.length,2,path);
    assert.ok(stamps.every(Number.isFinite),path);
    assert.ok(stamps[1]>=stamps[0] && stamps[0]>=0,path);
    record.duration=stamps[1]-stamps[0];
    const all=[...record.reported,...record.unread];
    record.status=all[1];
    assert.ok(record.status==="timed-out" || record.status==="ok",path);
    if (early) assert.equal(record.status,"timed-out",path);
    record.notified=record.status==="ok";
    record.prompt=record.duration<10000;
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
    assert.equal(Number(all[0]),record.duration,path);
    assert.deepEqual([...record.reported,...record.unread],[String(record.duration),record.status],path);
    assert.deepEqual(record.polled.filter(x=>x!==null),record.reported,path);
    assert.equal(record.reported.length,!record.notified?0:record.prompt?2:1,path);
    if (!record.notified) assert.equal(record.polled.length,0,path);
    assert.deepEqual(record.slept,[100],path);
    verify(record);
  } finally {
    port1.close();
    port2.close();
    if (worker) await worker.terminate();
  }
}
