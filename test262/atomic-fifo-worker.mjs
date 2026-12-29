import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { runBlockingWorker } from "./atomic-blocking-channel.mjs";
import { identifyChild, planFor } from "./atomic-fifo-meta.mjs";

const limits={timeout:12500};
const install=new Script(`host=>{
  const agent={};
  for (const name of ["receiveBroadcast","report","leaving"]) {
    agent[name]=(...args)=>host[name](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-fifo-worker-install.js"});

// Busy loops can sample many times. Count valid polls in the local
// realm, keeping the report and barrier checks independent.
const inspect=new Script(`(big,spin,id,park)=>{
  const ops=Atomics, proto=big?BigInt64Array.prototype:Int32Array.prototype;
  const log={proto,prior:null,spins:0,entered:false,waiting:false,returned:false};
  const zero=big?0n:0,one=big?1n:1;
  ops.add=new Proxy(ops.add,{
    apply(fn,self,args) {
      if (self!==ops || log.view || args.length!==3 || args[1]!== (spin?4:1) ||
          args[2]!==one) throw new Error("readiness add");
      log.view=args[0];
      log.prior=Reflect.apply(fn,self,args);
      return log.prior;
    }
  });
  const key=spin?"load":"compareExchange";
  ops[key]=new Proxy(ops[key],{
    apply(fn,self,args) {
      if (self!==ops || log.entered || args[0]!==log.view ||
          (spin ? args.length!==2 || args[1]!==1+id :
            args.length!==4 || args[1]!==2 || args[2]!==zero || args[3]!==one)) {
        throw new Error("gate operands");
      }
      const result=Reflect.apply(fn,self,args);
      if (result===(spin?one:zero)) log.entered=true;
      else if (result===(spin?zero:one)) log.spins++;
      else throw new Error("gate result");
      return result;
    }
  });
  ops.wait=new Proxy(ops.wait,{
    apply(fn,self,args) {
      if (self!==ops || !log.entered || log.waiting || args.length!==3 ||
          args[0]!==log.view || args[1]!==0 || args[2]!==zero) throw new Error("wait operands");
      log.waiting=true;
      park();
      const value=Reflect.apply(fn,self,args);
      if (value!=="ok") throw new Error("wait result");
      log.returned=true;
      return value;
    }
  });
  return log;
}`,{filename:"atomic-fifo-worker-ops.js"});

const dispatch=new Script("invoke=>{globalThis.executeWorker=()=>invoke();}");
const enter=new Script("executeWorker()",{filename:"atomic-fifo-worker-call.js"});

async function run({receive,pause,write}) {
  const {path,id,mode,code}=workerData;
  const spec=identifyChild(path,id,code),plan=planFor(spec.kind);
  const {big,width,bytes,spin}=plan;
  assert.equal(spec.child.length,3,path);
  assert.ok(["plain","observed","late",...(spin?["gap"]:[])].includes(mode));
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  let action,left=false,firstTicket=null,held=false,reports=0,parked=false;
  function park() {
    assert.equal(parked,false,path);
    assert.equal(reports,1,path);
    parked=true;
    workerData.port.postMessage({op:"park",data:{held}});
    if (held) pause();
  }
  const observed=mode==="plain"?null:inspect.runInContext(ctx,limits)(big,spin,id,park);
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
      if (!reports) {
        assert.equal(value,id,path);
        if (observed) {
          const {view,entered,waiting,returned,proto}=observed;
          assert.ok(entered && !waiting && !returned,path);
          assert.equal(view.buffer,buffer,path);
          assert.equal(Object.getPrototypeOf(view),proto,path);
          assert.equal(view.byteOffset,0,path);
          assert.equal(view.length,width,path);
        }
        // The initial mailbox ticket determines which worker to hold
        // even if a different agent was launched first.
        firstTicket=Atomics.add(workerData.tickets,0,1);
        assert.ok(firstTicket>=0 && firstTicket<3,path);
        held=mode==="gap" || (mode==="late" && firstTicket===0);
        workerData.port.postMessage({op:"entered",
          data:{prior:observed?.prior,spins:observed?.spins,firstTicket}});
        workerData.port.postMessage({op:"report",ticket:firstTicket,text:String(value)});
        reports++;
        if (!observed) park();
        return;
      }
      assert.equal(parked,true,path);
      if (observed) assert.equal(observed.returned,true,path);
      if (spin) {
        assert.equal(reports,1,path);
        assert.equal(value,id,path);
      } else {
        assert.ok(reports<=2,path);
        assert.equal(value,reports===1?"ok":id,path);
      }
      reports++;
      write(String(value));
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.equal(left,false,path);
      assert.equal(reports,spin?2:3,path);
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
  return {reports,left};
}

try { await runBlockingWorker(workerData,run); }
finally { parentPort.close(); }
