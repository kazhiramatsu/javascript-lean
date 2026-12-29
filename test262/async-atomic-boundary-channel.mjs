import assert from "node:assert/strict";
import { Worker, MessageChannel, receiveMessageOnPort } from "node:worker_threads";
import { performance } from "node:perf_hooks";

// One worker owns its own data. Invocation may poll before the
// first message arrives. Only the failure watchdog reads a clock.
export async function withAgent(path,inspect,workerURL,authenticate,invoke) {
  const {port1,port2}=new MessageChannel();
  const delay=new Int32Array(new SharedArrayBuffer(4));
  const end=performance.now()+8000;
  let worker,exited,failed;
  const log={reported:[],polled:[]};
  function watchdog(stage) {
    if (performance.now()>end) throw new Error(path+" agent watchdog at "+stage);
  }
  function take(blocking,stage) {
    for (;;) {
      watchdog(stage);
      if (failed) throw failed;
      const packet=receiveMessageOnPort(port1);
      if (packet) {
        const event=packet.message;
        if (event.op==="error") throw new Error(path+" worker failed: "+event.reason);
        return event;
      }
      if (!blocking) return null;
      Atomics.wait(delay,0,0,1);
    }
  }
  const host={
    start(code) {
      assert.equal(arguments.length,1,path);
      assert.equal(worker,undefined,path);
      authenticate(path,code);
      worker=new Worker(workerURL,{
        workerData:{path,code,inspect,port:port2},transferList:[port2],
        execArgv:[],env:{},stdin:false,stdout:false,stderr:false
      });
      exited=new Promise(resolve=>worker.once("exit",resolve));
      worker.on("error",error=>{failed=error;});
      assert.equal(take(true,"start").op,"ready",path);
    },
    getReport() {
      assert.equal(arguments.length,0,path);
      assert.ok(worker,path);
      const event=take(false,"report");
      if (event===null) {
        log.polled.push(null);
        return null;
      }
      assert.equal(event.op,"report",path);
      assert.equal(typeof event.text,"string",path);
      log.reported.push(event.text);
      log.polled.push(event.text);
      return event.text;
    },
    watchdog
  };
  try {
    const finish=await invoke(host);
    assert.ok(worker,path);
    assert.equal(take(true,"leaving").op,"done",path);
    let timer;
    try {
      const code=await Promise.race([exited,new Promise((_,reject)=>{
        timer=setTimeout(()=>reject(new Error("missing worker exit: "+path)),3000);
      })]);
      if (failed) throw failed;
      assert.equal(code,0,path);
    } finally {
      clearTimeout(timer);
    }
    assert.equal(receiveMessageOnPort(port1),undefined,path);
    finish(log);
  } finally {
    port1.close();
    port2.close();
    if (worker) await worker.terminate();
  }
}
