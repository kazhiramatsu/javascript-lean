import assert from "node:assert/strict";
import { Worker, MessageChannel, receiveMessageOnPort } from "node:worker_threads";
import { performance } from "node:perf_hooks";

// Give each participant its own message channel and VM. A private host
// ticket counter linearizes report publication across the channels. A
// later packet can arrive first, but getReport cannot consume it first.
export async function withBlockingAgents(path,mode,agents,url,identify,invoke,batch=false) {
  assert.ok(Number.isInteger(agents) && 1<=agents && agents<=4,path);
  const workers=[],packets=new Map();
  const delay=new Int32Array(new SharedArrayBuffer(4));
  const tickets=new Int32Array(new SharedArrayBuffer(4));
  const end=performance.now()+16000;
  const log={reported:[],slept:[],misses:0,producers:[],buffer:null,
    completed:[],finished:[],releases:[]};
  let broadcasted=false,interrupted=null;
  const fifo=batch==="fifo";
  if (fifo) log.parked=[];
  if (batch) Object.assign(log,{entered:[],unread:[],stopped:[],exitCodes:[]});
  function watchdog(where) {
    if (performance.now()>end) throw new Error(path+" blocking agent watchdog at "+where);
    for (const slot of workers) if (slot.failure) throw slot.failure;
  }
  function take(slot,blocking,where) {
    for (;;) {
      watchdog(where);
      const packet=receiveMessageOnPort(slot.port1);
      if (packet) {
        const event=packet.message;
        if (event.op==="error") throw new Error(path+" worker "+slot.id+": "+event.reason);
        return event;
      }
      if (!blocking) return null;
      Atomics.wait(delay,0,0,1);
    }
  }
  function collect(slot,event) {
    if (batch && event.op==="entered") {
      assert.ok(!log.entered[slot.id],path);
      log.entered[slot.id]=event.data;
      return;
    }
    if (batch) assert.ok(log.entered[slot.id],path);
    if (fifo && event.op==="park") {
      assert.ok(!log.parked[slot.id],path);
      log.parked[slot.id]=event.data;
      return;
    }
    assert.equal(event.op,"report",path);
    assert.equal(typeof event.text,"string",path);
    assert.ok(Number.isSafeInteger(event.ticket),path);
    assert.ok(event.ticket>=log.reported.length && !packets.has(event.ticket),path);
    packets.set(event.ticket,{id:slot.id,text:event.text});
  }
  function complete(slot,event) {
    assert.equal(event.op,"done",path);
    assert.equal(slot.done,false,path);
    slot.done=true;
    log.completed[slot.id]=event.data;
    log.finished.push(slot.id);
  }
  const host={
    start(code) {
      assert.equal(arguments.length,1,path);
      assert.equal(broadcasted,false,path);
      const id=workers.length;
      assert.ok(id<agents,path);
      identify(path,id,code);
      const gate=new Int32Array(new SharedArrayBuffer(4));
      const {port1,port2}=new MessageChannel();
      const slot={port1,port2,id,gate,done:false};
      if (batch) slot.closed=new Promise(resolve=>port1.once("close",resolve));
      workers.push(slot);
      slot.worker=new Worker(url,{
        workerData:{path,id,code,mode,tickets,gate,port:port2},
        transferList:[port2],execArgv:[],env:{},stdin:false,stdout:false,stderr:false
      });
      slot.exited=new Promise(resolve=>slot.worker.once("exit",resolve));
      slot.worker.on("error",error=>{slot.failure=error;});
      assert.equal(take(slot,true,"start").op,"ready",path);
    },
    broadcast(buffer) {
      assert.equal(arguments.length,1,path);
      assert.equal(broadcasted,false,path);
      assert.equal(workers.length,agents,path);
      log.buffer=buffer;
      for (const slot of workers) slot.port1.postMessage({buffer,id:0});
      for (const slot of workers) assert.equal(take(slot,true,"broadcast").op,"received",path);
      broadcasted=true;
    },
    getReport() {
      assert.equal(arguments.length,0,path);
      assert.equal(broadcasted,true,path);
      watchdog("getReport");
      for (const slot of workers) {
        while (!slot.done) {
          const event=take(slot,false,"report");
          if (!event) break;
          if (event.op==="done") complete(slot,event);
          else collect(slot,event);
        }
      }
      const next=log.reported.length;
      if (!packets.has(next)) {
        log.misses++;
        return null;
      }
      const {id,text}=packets.get(next);
      packets.delete(next);
      log.producers.push(id);
      log.reported.push(text);
      return text;
    },
    sleep(ms) {
      assert.equal(arguments.length,1,path);
      assert.ok(ms===1 || ms===100,path);
      watchdog("sleep");
      log.slept.push(ms);
      Atomics.wait(delay,0,0,ms);
    },
    // This control cell is never visible to either source. Releasing it
    // permits the worker to enter wait. It never wakes a data waiter.
    release(id) {
      const slot=workers[id];
      assert.equal(broadcasted,true,path);
      assert.ok(slot && !slot.done,path);
      assert.equal(Atomics.load(slot.gate,0),0,path);
      log.releases.push(id);
      Atomics.store(slot.gate,0,1);
    }
  };
  // Only the authenticated batch or FIFO client can select this exit path. A
  // watchdog or an unrelated exception must never imply a missed wake.
  if (batch) host.interrupted=n=>{
    assert.equal(interrupted,null,path);
    assert.equal(broadcasted,true,path);
    assert.ok(Number.isSafeInteger(n) && 0<=n && n<agents,path);
    interrupted=n;
  };
  function harvest(n) {
    if (!fifo) {
      assert.equal(log.reported.length,0,path);
      assert.equal(log.misses,0,path);
    }
    const pending=()=>log.finished.length<n ||
      workers.some(slot=>!log.entered[slot.id] || (fifo && !log.parked[slot.id]));
    while (pending()) {
      watchdog("unread reports (inconclusive)");
      for (const slot of workers) {
        while (!slot.done) {
          const event=take(slot,false,"unread reports (inconclusive)");
          if (!event) break;
          if (event.op==="done") complete(slot,event);
          else collect(slot,event);
        }
      }
      if (pending()) {
        Atomics.wait(delay,0,0,1);
      }
    }
    assert.equal(log.finished.length,n,path);
    // In FIFO clients every successful pulse is followed by a full
    // report group before the failed comparison can actually run.
    const unread=fifo?0:n;
    assert.equal(packets.size,unread,path);
    assert.equal(Atomics.load(tickets,0),unread+log.reported.length,path);
    for (let ticket=0;ticket<unread;ticket++) {
      const mail=packets.get(ticket);
      assert.ok(mail && workers[mail.id].done,path);
      log.unread.push(mail);
    }
    if (!fifo) assert.deepEqual(log.unread.map(x=>x.id).sort(),[...log.finished].sort(),path);
    for (const slot of workers) if (!slot.done) {
      log.stopped.push(slot.id);
      slot.stop=slot.worker.terminate();
    }
  }
  try {
    const verify=await invoke(host);
    assert.equal(workers.length,agents,path);
    assert.equal(broadcasted,true,path);
    if (interrupted===null) {
      for (const slot of workers) {
        if (!slot.done) complete(slot,take(slot,true,"exit"));
      }
      assert.equal(packets.size,0,path);
      assert.equal(Atomics.load(tickets,0),log.reported.length,path);
    } else {
      harvest(interrupted);
    }
    let timer;
    try {
      const status=await Promise.race([
        Promise.all(workers.map(async slot=>{
          const code=await slot.exited;
          if (slot.stop) assert.equal(await slot.stop,code,path);
          return code;
        })),
        new Promise((_,reject)=>{
          timer=setTimeout(()=>reject(new Error(path+" missing worker exit")),3500);
        })
      ]);
      watchdog("joined");
      for (const slot of workers) {
        assert.equal(status[slot.id],slot.stop?1:0,path);
        if (batch) {
          assert.equal(slot.worker.threadId,-1,path);
          log.exitCodes[slot.id]=status[slot.id];
        }
      }
    } finally {
      clearTimeout(timer);
    }
    for (const slot of workers) assert.equal(receiveMessageOnPort(slot.port1),undefined,path);
    if (batch) {
      for (const slot of workers) slot.port1.close();
      let closing;
      try {
        await Promise.race([
          Promise.all(workers.map(slot=>slot.closed)),
          new Promise((_,reject)=>{
            closing=setTimeout(()=>reject(new Error(path+" missing port close")),3500);
          })
        ]);
      } finally {
        clearTimeout(closing);
      }
    }
    verify(log);
  } finally {
    for (const slot of workers) {
      slot.port1.close();
      slot.port2.close();
    }
    const closed=await Promise.allSettled(workers.map(slot=>slot.stop??slot.worker?.terminate()));
    for (const result of closed) if (result.status==="rejected") throw result.reason;
  }
}

export async function runBlockingWorker({port,gate,tickets,path},action) {
  function write(text) {
    const ticket=Atomics.add(tickets,0,1);
    port.postMessage({op:"report",ticket,text});
  }
  function pause() {
    const end=performance.now()+11000;
    while (Atomics.load(gate,0)===0) {
      if (performance.now()>end) throw new Error(path+" gate watchdog");
      Atomics.wait(gate,0,0,5);
    }
    assert.equal(Atomics.load(gate,0),1,path);
  }
  function receive() {
    const wait=new Promise((resolve,reject)=>{
      const timer=setTimeout(()=>reject(new Error(path+" missing broadcast")),9000);
      port.once("message",message=>{clearTimeout(timer);resolve(message);});
    });
    port.postMessage({op:"ready"});
    return wait.then(packet=>{
      port.postMessage({op:"received"});
      return packet;
    });
  }
  try {
    const data=await action({write,pause,receive});
    port.postMessage({op:"done",data});
  } catch (error) {
    port.postMessage({op:"error",reason:error.stack||String(error)});
    process.exitCode=1;
  } finally {
    port.close();
  }
}
