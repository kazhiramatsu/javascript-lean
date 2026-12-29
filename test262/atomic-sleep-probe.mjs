import assert from "node:assert/strict";
import { Script } from "node:vm";
import { limits } from "./atomic-suspend-probe.mjs";

export const timeText='The result of `(lapse >= TIMEOUT)` is true';
const statusText='$262.agent.getReport() returns "timed-out"';
export const statusFailure=statusText+' Expected SameValue(«"not-equal"», «"timed-out"») to be true';

// Capture all typed receivers and the completed assertions in a separate
// realm. The optional release is an external scheduler control only.
const probe=new Script(`(big,op,release)=>{
  const ops=Atomics, agent=$262.agent, zero=big?0n:0, one=big?1n:1;
  const log={proto:big?BigInt64Array.prototype:Int32Array.prototype,
    sab:SharedArrayBuffer.prototype,reads:[],checks:[],polls:0,ready:false};
  const apply=Reflect.apply;
  function record(fn) {
    return new Proxy(fn,{
      apply(fn,self,args) {
        const item={args};
        log.checks.push(item);
        try {
          const result=apply(fn,self,args);
          item.passed=true;
          return result;
        } catch (err) {
          item.passed=false;
          item.error=err;
          throw err;
        }
      }
    });
  }
  assert.sameValue=record(assert.sameValue);
  globalThis.assert=record(assert);
  ops.wait=new Proxy(ops.wait,{
    apply(fn,self,args) {
      if (self!==ops || log.capability) throw Error("safeBroadcast probe");
      const result=apply(fn,self,args);
      log.capability={args,result};
      return result;
    }
  });
  ops.load=new Proxy(ops.load,{
    apply(fn,self,args) {
      if (self!==ops || !log.capability || args.length!==2 || args[1]!==1 || log.ready) {
        throw Error("readiness access");
      }
      if (!log.view) log.view=args[0];
      if (log.view!==args[0]) throw Error("readiness receiver");
      const seen=apply(fn,self,args);
      if (seen===one) log.ready=true;
      else if (seen===zero) log.polls++;
      else throw Error("readiness word");
      return seen;
    }
  });
  if (op!=="none") {
    ops[op]=new Proxy(ops[op],{
      apply(fn,self,args) {
        if (self!==ops || !log.ready || log.write || log.reads.length) throw Error("write order");
        const before=[...args[0]];
        const result=apply(fn,self,args);
        log.write={args,result,before,after:[...args[0]]};
        if (release) release();
        return result;
      }
    });
  }
  agent.getReport=new Proxy(agent.getReport,{
    apply(fn,self,args) {
      if (self!==agent || !log.ready || args.length || log.reads.length>=2 ||
          (!!log.write)!==(op!=="none")) throw Error("report order");
      if (release && op==="none" && !log.reads.length) release();
      const value=apply(fn,self,args);
      log.reads.push(value);
      return value;
    }
  });
  ops.notify=new Proxy(ops.notify,{
    apply(fn,self,args) {
      if (self!==ops || log.notification || log.reads.length!==2) throw Error("notify order");
      const result=apply(fn,self,args);
      log.notification={result,args};
      return result;
    }
  });
  return log;
}`,{filename:"atomic-sleep-probe.js"});

export function inspect(ctx,plan,release) {
  return probe.runInContext(ctx,limits)(plan.big,plan.op,release);
}

export function verify(path,plan,view,reads,clockOK,status,log,error) {
  const {one,zero,op,value,big,name}=plan;
  assert.equal(log.view,view,path);
  assert.equal(log.ready,true,path);
  assert.ok(Number.isSafeInteger(log.polls) && log.polls>=0,path);
  assert.equal(Object.getPrototypeOf(view),log.proto,path);
  assert.equal(Object.getPrototypeOf(view.buffer),log.sab,path);
  const probeArgs=log.capability.args;
  assert.equal(log.capability.result,"not-equal",path);
  assert.equal(Object.getPrototypeOf(probeArgs[0]),log.proto,path);
  assert.equal(Object.getPrototypeOf(probeArgs[0].buffer),log.sab,path);
  assert.notEqual(probeArgs[0].buffer,view.buffer,path);
  assert.equal(probeArgs[0].byteLength,big?8:4,path);
  assert.deepEqual([...probeArgs[0]],[zero],path);
  assert.deepEqual([...probeArgs].slice(1),[0,one],path);
  assert.deepEqual([...log.reads],reads,path);
  assert.equal(!!log.write,op!=="none",path);
  if (log.write) {
    const call=log.write;
    assert.equal(call.args[0],view,path);
    assert.deepEqual([...call.args].slice(1),plan.args,path);
    assert.deepEqual([...call.before],[zero,one,zero,zero],path);
    assert.deepEqual([...call.after],[value,one,zero,zero],path);
    assert.equal(call.result,plan.reply,path);
  }
  const pass=clockOK && status==="timed-out";
  assert.equal(!!log.notification,pass,path);
  if (pass) {
    assert.equal(log.notification.args.length,2,path);
    assert.equal(log.notification.args[0],view,path);
    assert.equal(log.notification.args[1],0,path);
    assert.equal(log.notification.result,0,path);
  }
  const expected=[
    [one,one,"Reporting number of 'agents' equals the value of 'expected'"],
    [clockOK,timeText]
  ];
  if (clockOK) expected.push([status,"timed-out",statusText]);
  if (pass) expected.push([0,0,"Atomics.notify("+name+", 0) returns 0"]);
  assert.deepEqual(Array.from(log.checks,entry=>[...entry.args]),expected,path);
  for (let i=0;i<expected.length;i++) {
    const ok=pass || i<expected.length-1;
    assert.equal(log.checks[i].passed,ok,path);
    if (!ok) assert.equal(log.checks[i].error,error,path);
  }
}
