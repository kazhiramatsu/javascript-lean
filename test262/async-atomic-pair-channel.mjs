import assert from "node:assert/strict";
import { MessageChannel, Worker, receiveMessageOnPort } from "node:worker_threads";
import { performance } from "node:perf_hooks";
import { identifyChild } from "./async-atomic-pair-meta.mjs";

const workerURL=new URL("./async-atomic-pair-worker.mjs",import.meta.url);

// The private signal carries a gate for B and a report ticket counter.
// Neither cell aliases the test buffer. A port can overtake the other
// transport, so only return contiguous publication tickets to the caller.
export async function withAgents(path,plan,mode,invoke) {
  assert.ok(["plain","observed","missed"].includes(mode),path);
  const missed=mode==="missed", order=mode==="observed"?[1,0]:[0,1];
  const signal=new Int32Array(new SharedArrayBuffer(8));
  const delay=new Int32Array(new SharedArrayBuffer(4));
  const end=performance.now()+15000;
  const slots=[], published=[], registered=[];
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
  function collect(blocking) {
    for (const [i,item] of slots.entries()) {
      if (item.reported) continue;
      const packet=take(i,blocking,"report");
      if (!packet) continue;
      const {op,text,ticket}=packet;
      assert.equal(op,"report",path);
      assert.equal(text,i===0?"A ok":"B ok",path);
      assert.ok(ticket===0 || ticket===1,path);
      assert.equal(published[ticket],undefined,path);
      published[ticket]=text;
      item.reported=true;
    }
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
        if (missed && i===1) expect(i,"announced");
        else registeredAt(i);
      }
      broadcasted=true;
    },
    release(count) {
      assert.equal(missed,true,path);
      assert.equal(broadcasted,true,path);
      assert.equal(released,false,path);
      assert.equal(count,1,path);
      released=true;
      Atomics.store(signal,0,1);
      Atomics.notify(signal,0);
    },
    getReport() {
      assert.equal(arguments.length,0,path);
      assert.equal(broadcasted,true,path);
      assert.equal(missed,false,path);
      assert.ok(record.reported.length<2,path);
      collect(false);
      const text=published[record.reported.length]??null;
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
    assert.equal(released,missed,path);
    const view=plan.big ? new BigInt64Array(record.buffer) : new Int32Array(record.buffer);
    assert.deepEqual([...view],[plan.zero,plan.two,plan.zero,plan.zero],path);
    if (missed) {
      // The parent already finished with Test262Error. A's original
      // notification and B's later cleanup must remain distinguishable.
      registeredAt(1);
      const first=expect(0,"report");
      assert.deepEqual(first,{op:"report",text:"A ok",ticket:0},path);
      published[0]=first.text;
      slots[0].reported=true;
      assert.equal(Atomics.notify(view,0),1,path);
      collect(true);
      record.recovery.push(published[1]);
    }
    assert.deepEqual(registered,order,path);
    assert.equal(Atomics.notify(view,0),0,path);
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
    assert.deepEqual([...published].sort(),["A ok","B ok"],path);
    assert.deepEqual(record.reported,missed?[]:published,path);
    assert.deepEqual(record.polled.filter(x=>x!==null),record.reported,path);
    assert.deepEqual(record.recovery,missed?["B ok"]:[],path);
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
