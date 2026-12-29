import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { completionMonitor } from "./jobs.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { withAgent } from "./atomic-agent-channel.mjs";
import { asyncAtomicBoundaryFor, validateAsyncAtomicBoundary, observeAsyncAtomicBoundary } from "./async-atomic-boundary.mjs";
import * as paired from "./async-atomic-agent-meta.mjs";
import * as fast from "./async-atomic-fast-meta.mjs";

const {helpers}=paired;
const family=path=>fast.asyncAtomicFastFor(path) ? fast : paired;
const authenticate=(test,harness)=>family(test.row.path).authenticate(test,harness);

export const asyncAtomicAgentFor = path =>
  paired.asyncAtomicAgentFor(path) ?? fast.asyncAtomicFastFor(path) ?? asyncAtomicBoundaryFor(path);

export function validateAsyncAtomicAgent(row,profile) {
  if (asyncAtomicBoundaryFor(row.path)) return validateAsyncAtomicBoundary(row,profile);
  return fast.asyncAtomicFastFor(row.path)
    ? fast.validateAsyncAtomicFast(row,profile)
    : paired.validateAsyncAtomicAgent(row,profile);
}

export function asyncAtomicAgentProfile(profile) {
  return profile==="asyncAtomicBoundary" || profile==="asyncAtomicAgent" || profile==="asyncAtomicFast" || profile==="asyncAtomicExpiry";
}

const entry=fileURLToPath(import.meta.url);
const workerURL=new URL("./atomic-agent-worker.mjs",import.meta.url);
const limits={timeout:8000};

// Build main-realm methods with private, authenticated host closures.
// No host bridge is reachable through an exposed function constructor.
const install=new Script(`host => {
  const agent={};
  for (const method of ["start","broadcast","sleep","getReport","monotonicNow"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-agent-install.js"});

// Installed only in the second realm. Observe the original reactions
// without adding a subscriber to any of the promises.
const probe=new Script(`big => {
  "use strict";
  const log={ops:Atomics,agent:$262.agent,proto:big ? BigInt64Array.prototype : Int32Array.prototype,
    promise:Promise.prototype,async:Object.getPrototypeOf(async()=>{}),done:$DONE,
    sab:SharedArrayBuffer.prototype,notices:[],zeros:0,ready:0,
    registrations:[],reactions:[],requests:[],privateJobs:0};
  const zero=big ? 0n : 0, one=big ? 1n : 1;
  Atomics.load=new Proxy(Atomics.load,{
    apply(fn,self,args) {
      const result=Reflect.apply(fn,self,args);
      if (self!==Atomics || args.length!==2 || args[1]!==1 || log.ready===2) {
        throw new Error("unexpected readiness poll");
      }
      if (!log.view) log.view=args[0];
      if (args[0]!==log.view) throw new Error("readiness receiver changed");
      if (Object.is(result,zero) && !log.ready) log.zeros++;
      else if (Object.is(result,one)) log.ready++;
      else throw new Error("invalid readiness word");
      return result;
    }
  });
  Atomics.notify=new Proxy(Atomics.notify,{
    apply(fn,self,args) {
      const result=Reflect.apply(fn,self,args);
      log.notices.push({self,args,result,ready:log.ready,reads:log.requests.length});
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
}`,{filename:"async-atomic-agent-parent-observation.js"});

function verifyReactions(log,plan,path,record,result) {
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
  assert.deepEqual([...log.registrations].map(r=>r.ready),[0,0,2],path);
  const ready=record.polled[0]!==null;
  const count=plan.reports.length;
  assert.deepEqual([...log.registrations].map(r=>r.reads),[0,0,ready ? Math.min(count,2) : 1],path);
  // Only a single immediately readable report lets the callback
  // settle and run its final notification before native adoption.
  assert.equal(adopt.notified,ready && count===1 ? 1 : 0,path);
  assert.equal(log.privateJobs>0,record.polled.includes(null),path);
  assert.equal(log.reactions.length,3,path);
  const [entered,forwarded,done]=log.reactions;
  assert.equal(adopt.self,entered.result,path);
  assert.equal(entered.id,0,path);
  assert.equal(forwarded.id,2,path);
  assert.equal(done.id,1,path);
  for (const r of log.reactions) {
    assert.equal(r.branch,0,path);
    assert.equal(r.receiver,undefined,path);
    assert.equal(r.input.length,1,path);
    assert.equal(r.input[0],r===entered ? plan.one : undefined,path);
    assert.equal(r.ready,2,path);
    assert.equal(r.reads,r===entered ? 0 : count,path);
    assert.equal(r.notifications,r===entered ? 0 : 1,path);
    if (r!==entered) assert.equal(r.result,undefined,path);
  }
  const ps=[entry.self,entry.result,last.result,entered.result,adopt.result,
    ...[...log.requests].map(x=>x.result)];
  assert.equal(new Set(ps).size,5+count,path);
  for (const p of ps) assert.equal(Object.getPrototypeOf(p),log.promise,path);
}

function inspectParent(ctx,path,spec,plan) {
  const {one,big,stored,zero,reports}=plan;
  const log=probe.runInContext(ctx,limits)(big);
  const checks=literalProbes(ctx,path);
  return (record,result)=>{
    const view=new Script(big ? "i64a" : "i32a").runInContext(ctx,limits);
    assert.equal(log.view,view,path);
    assert.equal(log.ready,2,path);
    assert.equal(Object.getPrototypeOf(view),log.proto,path);
    assert.equal(view.buffer,record.buffer,path);
    assert.equal(Object.getPrototypeOf(view.buffer),log.sab,path);
    assert.equal(view.buffer.byteLength,plan.bytes,path);
    assert.equal(view.byteOffset,0,path);
    assert.deepEqual([...view],[stored ? plan.saved : zero,one,zero,zero],path);
    assert.equal(log.helper.ready,0,path);
    assert.equal(log.helper.self,log.agent,path);
    assert.equal(log.helper.args[0],view,path);
    assert.deepEqual([...log.helper.args].slice(1),[1,one],path);
    assert.equal(log.requests.length,reports.length,path);
    for (const call of log.requests) {
      assert.equal(call.self,log.agent,path);
      assert.equal(call.args.length,0,path);
      assert.equal(call.ready,2,path);
    }
    assert.equal(log.notices.length,1,path);
    const note=log.notices[0];
    assert.equal(note.self,log.ops,path);
    assert.equal(note.ready,2,path);
    assert.equal(note.reads,reports.length,path);
    assert.equal(note.args[0],view,path);
    assert.deepEqual([...note.args].slice(1),stored ? [0,1] : [0],path);
    assert.equal(note.result,0,path);
    verifyReactions(log,plan,path,record,result);
    checks.same("function",'The value of `typeof Atomics.waitAsync` is "function"');
    checks.same(one,"Reporting number of 'agents' equals the value of 'expected'");
    checks.same(one,'The value of `agentCount` is '+(big ? '1n' : '1'));
    for (const [i,value] of reports.entries()) {
      const label=stored && big && i===0 ? "must return the same value returned by value.toString()" :
        'resolves to the value "' + value + '"';
      checks.same(value,"(await $262.agent.getReportAsync()) "+label);
    }
    const ctor=big ? "BigInt64Array" : "Int32Array";
    checks.same(0,"Atomics.notify(new "+ctor+"(new SharedArrayBuffer("+ctor+
      ".BYTES_PER_ELEMENT * 4)), 0"+(stored ? ", 1" : "")+") must return 0");
    checks.finish(spec.probes+1);
  };
}

async function observe(test,harness,mode,inspect) {
  const {path}=test.row;
  const {identifyChild,planFor}=family(path);
  const spec=authenticate(test,harness),plan=planFor(spec.kind);
  await withAgent(path,inspect,workerURL,identifyChild,async host=>{
    const ctx=createContext({},{
      microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
    });
    install.runInContext(ctx,limits)(host);
    for (const name of helpers.keys()) {
      new Script(harness.get(name),{filename:name}).runInContext(ctx,limits);
    }
    const finish=completionMonitor(ctx,path,false,spec.probes+1,false,true,1);
    const verify=inspect ? inspectParent(ctx,path,spec,plan) : null;
    const proto=new Script("Promise.prototype").runInContext(ctx,limits);
    const source=(mode==="strict" ? '"use strict";\n' : "")+test.source;
    const result=new Script(source,{filename:path}).runInContext(ctx,limits);
    assert.equal(Object.getPrototypeOf(result),proto,path);
    await finish();
    return record=>{
      assert.deepEqual(record.reported,plan.reports,path);
      assert.deepEqual(record.polled.filter(v=>v!==null),record.reported,path);
      assert.deepEqual(record.slept,[100],path);
      verify?.(record,result);
    };
  });
}

export function observeAsyncAtomicAgent(cases,harness) {
  const boundary=cases.filter(c=>c.profile==="asyncAtomicBoundary");
  const ordinary=cases.filter(c=>c.profile!=="asyncAtomicBoundary");
  return observeAsyncAtomicBoundary(boundary,harness)+observeOrdinaryAtomicAgent(ordinary,harness);
}

function observeOrdinaryAtomicAgent(cases,harness) {
  if (!cases.length) return 0;
  const tests=cases.map(({row,profile,source})=>{
    const test={row,profile,source};
    authenticate(test,harness);
    return test;
  });
  const expected=tests.reduce((n,t)=>n+t.row.modes.length,0);
  const scripts=[...helpers.keys()].map(name=>[name,harness.get(name)]);
  const count=execFileSync(process.execPath,["--unhandled-rejections=strict",entry],{
    input:JSON.stringify({tests,scripts}),encoding:"utf8",stdio:"pipe",timeout:120000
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
      for (const inspect of [false,true]) {
        try { await observe(test,harness,mode,inspect); }
        catch (error) {
          const label=test.row.path+" "+mode+(inspect ? " inspection" : " original");
          throw new Error(label,{cause:error});
        }
      }
      count++;
    }
  }
  process.stdout.write(String(count)+"\n");
}
