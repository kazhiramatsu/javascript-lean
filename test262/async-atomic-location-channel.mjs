import assert from "node:assert/strict";
import { MessageChannel, Worker, receiveMessageOnPort } from "node:worker_threads";
import { performance } from "node:perf_hooks";
import { identifyChild } from "./async-atomic-location-meta.mjs";

const workerURL=new URL("./async-atomic-location-worker.mjs",import.meta.url);

// Both agents report the same string. Distinguish them by worker port
// and require the same order from independently issued private tickets.
export async function withAgents(path,plan,mode,invoke) {
  assert.ok(["plain","observed","justInTime","stopB","stopA"].includes(mode),path);
  const missed=mode==="stopA"||mode==="stopB";
  const order=mode==="plain"||mode==="stopB"?[0,1]:[1,0];
  const held=missed||mode==="justInTime";
  const reads=mode==="stopB"?0:mode==="stopA"?1:2;
  const signal=new Int32Array(new SharedArrayBuffer(8));
  const delay=new Int32Array(new SharedArrayBuffer(4));
  const end=performance.now()+15000;
  const slots=[], registered=[];
  let failure,broadcasted=false,released=false;
  const record={reported:[],polled:[],slept:[],recovery:[],buffer:null};
  function watchdog(where) {
    if (failure) throw failure;
    if (performance.now()>end) throw new Error(path+" watchdog at "+where);
  }
  function take(i,blocking,where) {
    for (;;) {
      watchdog(where);
      const packet=receiveMessageOnPort(slots[i].port1);
      if (packet) {
        const message=packet.message;
        if (message.op==="error") throw new Error(path+" worker error: "+message.reason);
        return message;
      }
      if (!blocking) return null;
      Atomics.wait(delay,0,0,1);
    }
  }
  function expect(i,op) {
    const event=take(i,true,op);
    assert.equal(event.op,op,path);
    return event;
  }
  function registeredAt(i) {
    const event=expect(i,"registered");
    assert.equal(i,order[registered.length],path);
    const previous=registered.length===0?plan.zero:plan.one;
    assert.equal(event.previous,mode==="plain"?undefined:previous,path);
    registered.push(i);
  }
  function report(blocking,i) {
    const item=slots[i];
    assert.equal(item.reported,false,path);
    const packet=take(i,blocking,"report from "+i);
    if (!packet) return null;
    assert.deepEqual(packet,{op:"report",ticket:1-i,text:"ok"},path);
    item.reported=true;
    return packet.text;
  }
  const host={
    start(code) {
      assert.equal(arguments.length,1,path);
      const slot=slots.length;
      identifyChild(path,code,slot);
      const {port1,port2}=new MessageChannel();
      const item={port1,port2,reported:false};
      slots.push(item);
      item.worker=new Worker(workerURL,{
        workerData:{path,code,mode,signal,slot,port:port2},transferList:[port2],
        execArgv:[],env:{},stdin:false,stdout:false,stderr:false
      });
      item.exited=new Promise(resolve=>item.worker.once("exit",resolve));
      item.worker.on("error",error=>{failure=error;});
      expect(slot,"ready");
    },
    broadcast(buffer) {
      assert.equal(arguments.length,1,path);
      assert.equal(slots.length,2,path);
      assert.equal(broadcasted,false,path);
      assert.equal(buffer.byteLength,plan.bytes,path);
      record.buffer=buffer;
      for (const i of order) {
        slots[i].port1.postMessage({buffer,id:0});
        if (held && i===order[1]) expect(i,"announced");
        else registeredAt(i);
      }
      broadcasted=true;
    },
    notice(index,count) {
      if (!held || index!==(mode==="stopA"?0:2)) return;
      assert.equal(broadcasted,true,path);
      assert.equal(released,false,path);
      assert.equal(count,missed?0:1,path);
      released=true;
      Atomics.store(signal,0,1);
      Atomics.notify(signal,0);
      registeredAt(order[1]);
    },
    getReport() {
      assert.equal(arguments.length,0,path);
      assert.equal(broadcasted,true,path);
      assert.ok(record.reported.length<reads,path);
      const text=report(false,1-record.reported.length);
      record.polled.push(text);
      if (text!==null) record.reported.push(text);
      return text;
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
    assert.equal(released,held,path);
    const view=plan.big ? new BigInt64Array(record.buffer) : new Int32Array(record.buffer);
    assert.deepEqual([...view],[plan.zero,plan.zero,plan.zero,plan.zero,plan.two],path);
    assert.deepEqual(registered,order,path);
    assert.equal(record.reported.length,reads,path);
    // Check the exact remaining membership after the tested completion.
    // Cleanup for B precedes cleanup for A and never affects its result.
    for (const slot of [1,0]) {
      const index=2*slot, missing=slot===1?mode==="stopB":missed;
      assert.equal(Atomics.notify(view,index),missing?1:0,path);
      if (missing) record.recovery.push(report(true,slot));
    }
    for (const index of [0,1,2,3,4]) assert.equal(Atomics.notify(view,index),0,path);
    for (const i of order) expect(i,"done");
    let timer;
    try {
      const codes=await Promise.race([Promise.all(slots.map(s=>s.exited)),new Promise((_,reject)=>{
        timer=setTimeout(()=>reject(new Error("missing worker exit: "+path)),3000);
      })]);
      if (failure) throw failure;
      assert.deepEqual(codes,[0,0],path);
    } finally {
      clearTimeout(timer);
    }
    for (const item of slots) {
      assert.equal(item.reported,true,path);
      assert.equal(receiveMessageOnPort(item.port1),undefined,path);
    }
    assert.equal(Atomics.load(signal,1),2,path);
    assert.deepEqual(record.reported,Array(reads).fill("ok"),path);
    assert.deepEqual(record.polled.filter(x=>x!==null),record.reported,path);
    assert.deepEqual(record.recovery,Array(2-reads).fill("ok"),path);
    assert.deepEqual(record.slept,[100],path);
    verify(record);
  } finally {
    for (const {port1,port2} of slots) {
      port1.close();
      port2.close();
    }
    await Promise.all(slots.map(item=>item.worker?.terminate()));
  }
}
