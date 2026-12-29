import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { completionMonitor } from "./jobs.mjs";
import { withAgents } from "./async-atomic-pair-channel.mjs";
import { helpers, authenticate, planFor } from "./async-atomic-pair-meta.mjs";
export { asyncAtomicPairFor, validateAsyncAtomicPair } from "./async-atomic-pair-meta.mjs";

const entry=fileURLToPath(import.meta.url);
const limits={timeout:8000};
const install=new Script(`bridge => {
  const agent={};
  for (const key of ["start","broadcast","getReport","sleep"]) {
    agent[key]=(...args)=>bridge[key](...args);
  }
  globalThis.$262={agent};
  globalThis.setTimeout=(...args)=>bridge.schedule(...args);
}`,{filename:"pair-install.js"});

const probe=new Script(`(big,release) => {
  "use strict";
  const log={ops:Atomics,agent:$262.agent,proto:big ? BigInt64Array.prototype : Int32Array.prototype,
    promise:Promise.prototype,async:Object.getPrototypeOf(async()=>{}),done:$DONE,
    sab:SharedArrayBuffer.prototype,notices:[],zeros:0,ready:0,
    registrations:[],reactions:[],requests:[],privateJobs:0,sorts:[],array:Array.prototype};
  const zero=big ? 0n : 0, two=big ? 2n : 2;
  Atomics.load=new Proxy(Atomics.load,{
    apply(fn,self,args) {
      const result=Reflect.apply(fn,self,args);
      if (self!==Atomics || args.length!==2 || args[1]!==1 || log.ready===2) {
        throw new Error("unexpected readiness poll");
      }
      if (!log.view) log.view=args[0];
      if (args[0]!==log.view) throw new Error("readiness receiver changed");
      if (Object.is(result,zero) && !log.ready) log.zeros++;
      else if (Object.is(result,two)) log.ready++;
      else throw new Error("invalid readiness word");
      return result;
    }
  });
  Atomics.notify=new Proxy(Atomics.notify,{
    apply(fn,self,args) {
      const result=Reflect.apply(fn,self,args);
      if (release) release(result);
      log.notices.push({self,args,result,ready:log.ready,reads:log.requests.length});
      return result;
    }
  });
  Array.prototype.sort=new Proxy(Array.prototype.sort,{
    apply(fn,self,args) {
      const before=[...self];
      const result=Reflect.apply(fn,self,args);
      log.sorts.push({before,after:[...self],args,self,result,reads:log.requests.length});
      return result;
    }
  });
  const agent=$262.agent;
  for (const key of ["getReportAsync","safeBroadcastAsync"]) {
    agent[key]=new Proxy(agent[key],{
      apply(fn,self,args) {
        const result=Reflect.apply(fn,self,args);
        const call={self,args,result,ready:log.ready};
        if (key==="getReportAsync") log.requests.push(call);
        else if (log.helper) throw new Error("second broadcast");
        else log.helper=call;
        return result;
      }
    });
  }
  Promise.prototype.then=new Proxy(Promise.prototype.then,{
    apply(fn,self,args) {
      // The harness uses a private one-argument then loop while an
      // asynchronous report is missing. Keep only its count.
      const id=log.registrations.length;
      if (id>=2 && args.length===1 && args[0]?.name==="check") {
        log.privateJobs++;
        return Reflect.apply(fn,self,args);
      }
      const reg={self,original:[...args],ready:log.ready,
        reads:log.requests.length,notified:log.notices.length};
      log.registrations.push(reg);
      for (let branch=0; branch<args.length; branch++) {
        args[branch]=new Proxy(args[branch],{
          apply(callback,receiver,input) {
            const e={id,branch,input,receiver,ready:log.ready,reads:log.requests.length,
              notifications:log.notices.length};
            log.reactions.push(e);
            e.result=Reflect.apply(callback,receiver,input);
            return e.result;
          }
        });
      }
      reg.result=Reflect.apply(fn,self,args);
      return reg.result;
    }
  });
  return log;
}`,{filename:"async-atomic-pair-parent-observation.js"});

function verifyReactions(log,plan,path,result,missed,reason,record) {
  const [entry,last,adopt]=log.registrations;
  assert.equal(log.registrations.length,3,path);
  assert.equal(entry.self,log.helper.result,path);
  assert.equal(entry.original.length,1,path);
  assert.equal(Object.getPrototypeOf(entry.original[0]),log.async,path);
  assert.equal(last.self,entry.result,path);
  assert.equal(last.original.length,2,path);
  assert.equal(last.original[0],log.done,path);
  assert.equal(last.original[1],log.done,path);
  assert.equal(last.result,result,path);
  assert.equal(adopt.original.length,2,path);
  assert.notEqual(adopt.original[0],adopt.original[1],path);
  const count=missed?0:2;
  const atAdopt=missed?0:record.polled[0]===null?1:2;
  assert.deepEqual([...log.registrations].map(r=>r.ready),[0,0,2],path);
  assert.deepEqual([...log.registrations].map(r=>r.reads),[0,0,atAdopt],path);
  assert.equal(adopt.notified,1,path);
  assert.equal(log.privateJobs,0,path);
  assert.equal(log.reactions.length,3,path);
  const [entered,forwarded,done]=log.reactions;
  assert.equal(adopt.self,entered.result,path);
  assert.equal(entered.id,0,path);
  assert.equal(forwarded.id,2,path);
  assert.equal(done.id,1,path);
  for (const r of log.reactions) {
    assert.equal(r.branch,r===entered||!missed?0:1,path);
    assert.equal(r.receiver,undefined,path);
    assert.equal(r.input.length,1,path);
    assert.equal(r.input[0],r===entered?plan.two:reason,path);
    assert.equal(r.ready,2,path);
    assert.equal(r.reads,r===entered?0:count,path);
    assert.equal(r.notifications,r===entered?0:1,path);
    if (r!==entered) assert.equal(r.result,undefined,path);
  }
  const ps=[entry.self,entry.result,last.result,entered.result,adopt.result,
    ...[...log.requests].map(x=>x.result)];
  assert.equal(new Set(ps).size,5+count,path);
  for (const p of ps) assert.equal(Object.getPrototypeOf(p),log.promise,path);
}

function inspectParent(ctx,path,plan,missed,host) {
  const {two,big,zero}=plan;
  const log=probe.runInContext(ctx,limits)(big,missed?host.release:null);
  const checks=[];
  let reason;
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      checks.push([...args]);
      try { return Reflect.apply(fn,self,args); }
      catch (e) { reason=e; throw e; }
    }
  });
  return (record,result)=>{
    const view=new Script(big?"i64a":"i32a").runInContext(ctx,limits);
    assert.equal(log.view,view,path);
    assert.equal(log.zeros,0,path);
    assert.equal(log.ready,2,path);
    assert.equal(Object.getPrototypeOf(view),log.proto,path);
    assert.equal(view.buffer,record.buffer,path);
    assert.equal(Object.getPrototypeOf(view.buffer),log.sab,path);
    assert.equal(view.buffer.byteLength,plan.bytes,path);
    assert.equal(view.byteOffset,0,path);
    assert.deepEqual([...view],[zero,two,zero,zero],path);
    assert.equal(log.helper.self,log.agent,path);
    assert.equal(log.helper.ready,0,path);
    assert.equal(log.helper.args[0],view,path);
    assert.deepEqual([...log.helper.args].slice(1),[1,two],path);
    assert.equal(log.requests.length,missed?0:2,path);
    for (const call of log.requests) {
      assert.equal(call.self,log.agent,path);
      assert.equal(call.args.length,0,path);
      assert.equal(call.ready,2,path);
    }
    assert.equal(log.notices.length,1,path);
    const note=log.notices[0];
    assert.equal(note.self,log.ops,path);
    assert.equal(note.ready,2,path);
    assert.equal(note.reads,0,path);
    assert.equal(note.args[0],view,path);
    assert.deepEqual([...note.args].slice(1),[0,2],path);
    assert.equal(note.result,missed?1:2,path);
    const ctor=big?"BigInt64Array":"Int32Array";
    const text="Atomics.notify(new "+ctor+"(new SharedArrayBuffer("+ctor+
      ".BYTES_PER_ELEMENT * 4)), 0, 2) must return the value of NOTIFYCOUNT";
    const expected=[
      ["function","function",'The value of `typeof Atomics.waitAsync` is "function"'],
      [two,two,"Reporting number of 'agents' equals the value of 'expected'"],
      [two,two,big?"The value of `agentCount` must return the same value returned by BigInt(NUMAGENT)":
        "The value of `agentCount` is expected to equal the value of NUMAGENT"],
      [missed?1:2,2,text]
    ];
    assert.equal(log.sorts.length,missed?0:1,path);
    if (missed) {
      assert.equal(Object.getPrototypeOf(reason),ctx.Test262Error.prototype,path);
      assert.equal(reason.message,text+" Expected SameValue(«1», «2») to be true",path);
    } else {
      assert.equal(reason,undefined,path);
      const sorted=log.sorts[0];
      assert.equal(sorted.self,sorted.result,path);
      assert.equal(Object.getPrototypeOf(sorted.self),log.array,path);
      assert.equal(sorted.args.length,0,path);
      assert.equal(sorted.reads,2,path);
      assert.deepEqual([...sorted.before],record.reported,path);
      assert.deepEqual([...sorted.after],["A ok","B ok"],path);
      assert.deepEqual([...sorted.result],["A ok","B ok"],path);
      expected.push(["A ok","A ok",'The value of reports[0] is "A ok"'],
        ["B ok","B ok",'The value of reports[1] is "B ok"']);
    }
    assert.deepEqual(checks,expected,path);
    verifyReactions(log,plan,path,result,missed,reason,record);
  };
}

async function observe(test,harness,strict,schedule) {
  const {path}=test.row;
  const spec=authenticate(test,harness),plan=planFor(spec.kind);
  const missed=schedule==="missed";
  await withAgents(path,plan,schedule,async host=>{
    const ctx=createContext({},{
      microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
    });
    const timers=[];
    function scheduleTimer(fn,delay) {
      assert.equal(arguments.length,2,path);
      assert.equal(typeof fn,"function",path);
      assert.equal(delay,1000,path);
      assert.equal(timers.length,0,path);
      timers.push({fn,delay});
    }
    // The pinned helper explicitly waits for this timer only on a miss.
    // Never infer delivery or test success from a delay.
    async function checkpoint(realm,complete) {
      while (!complete()) {
        host.watchdog("getReportAsync");
        assert.equal(timers.length,1,path);
        const {fn,delay}=timers.shift();
        await new Promise(resolve=>setTimeout(resolve,delay));
        host.watchdog("getReportAsync callback");
        Object.defineProperty(realm,"__pairPoll",{value:fn,configurable:true});
        try {
          new Script("(0,__pairPoll)()").runInContext(realm,limits);
        } finally {
          delete realm.__pairPoll;
        }
      }
      assert.equal(timers.length,0,path);
    }
    install.runInContext(ctx,limits)({...host,schedule:scheduleTimer});
    for (const name of helpers.keys()) {
      new Script(harness.get(name),{filename:name}).runInContext(ctx,limits);
    }
    const finish=completionMonitor(ctx,path,missed,spec.probes+(missed?-1:1),false,true,1,checkpoint);
    const verify=schedule==="plain"?null:inspectParent(ctx,path,plan,missed,host);
    const proto=new Script("Promise.prototype").runInContext(ctx,limits);
    const source=(strict==="strict"?'"use strict";\n':"")+test.source;
    const result=new Script(source,{filename:path}).runInContext(ctx,limits);
    assert.equal(Object.getPrototypeOf(result),proto,path);
    await finish();
    return record=>verify?.(record,result);
  });
}

export function observeAsyncAtomicPair(cases,harness) {
  if (!cases.length) return 0;
  const tests=cases.map(({row,profile,source})=>{
    const test={row,profile,source};
    authenticate(test,harness);
    return test;
  });
  const expected=tests.reduce((n,t)=>n+t.row.modes.length,0);
  const scripts=[...helpers.keys()].map(name=>[name,harness.get(name)]);
  const count=execFileSync(process.execPath,["--unhandled-rejections=strict",entry],{
    input:JSON.stringify({tests,scripts}),encoding:"utf8",stdio:"pipe",timeout:180000
  });
  assert.equal(count,String(expected)+"\n");
  return expected;
}

if (isMainThread && process.argv[1]===entry) {
  const {tests,scripts}=JSON.parse(readFileSync(0,"utf8"));
  const harness=new Map(scripts);
  let count=0;
  for (const test of tests) {
    authenticate(test,harness);
    for (const mode of test.row.modes) {
      for (const schedule of ["plain","observed","missed"]) {
        try { await observe(test,harness,mode,schedule); }
        catch (error) {
          const label=test.row.path+" "+mode+" "+schedule;
          throw new Error(label,{cause:error});
        }
      }
      count++;
    }
  }
  process.stdout.write(String(count)+"\n");
}
