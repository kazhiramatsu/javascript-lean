import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { withBlockingAgents } from "./atomic-blocking-channel.mjs";
import { authenticate, identifyChild, planFor } from "./atomic-suspend-meta.mjs";

export { validateAtomicSuspend, atomicSuspendProfile } from "./atomic-suspend-meta.mjs";

const entry=fileURLToPath(import.meta.url);
const workerURL=new URL("./atomic-suspend-worker.mjs",import.meta.url);
import { limits, requireBlocking, instrument, verify } from "./atomic-suspend-probe.mjs";

// Build main-realm methods with private, authenticated host closures.
// No host bridge is reachable through an exposed function constructor.
const install=new Script(`host => {
  const agent={};
  for (const method of ["start","broadcast","sleep","getReport"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-suspend-install.js"});

const observes=new Script(`worker=>{
  const log={checks:[],read:[],ready:false};
  const ops=Atomics;
  assert.sameValue=new Proxy(assert.sameValue,{
    apply(fn,self,args) {
      const answer=Reflect.apply(fn,self,args);
      log.checks.push(args);
      return answer;
    }
  });
  if (!worker) return log;
  ops.wait=new Proxy(ops.wait,{
    apply(fn,self,args) {
      if (self!==ops || log.sample) throw new Error("capability probe");
      const result=Reflect.apply(fn,self,args);
      log.sample={args,result};
      return result;
    }
  });
  ops.load=new Proxy(ops.load,{
    apply(fn,self,args) {
      if (!log.sample || self!==ops || log.ready || args.length!==2 || args[1]!==1) {
        throw new Error("readiness poll");
      }
      if (!log.view) log.view=args[0];
      if (log.view!==args[0]) throw new Error("readiness view");
      const r=Reflect.apply(fn,self,args);
      const big=args[0] instanceof BigInt64Array;
      if (Object.is(r,big?1n:1)) log.ready=true;
      else if (!Object.is(r,big?0n:0)) throw new Error("readiness load");
      return r;
    }
  });
  const agent=$262.agent;
  agent.getReport=new Proxy(agent.getReport,{
    apply(fn,self,args) {
      if (!log.ready || log.notice || args.length!==0) throw new Error("report order");
      const value=Reflect.apply(fn,self,args);
      log.read.push(value);
      return value;
    }
  });
  ops.notify=new Proxy(ops.notify,{
    apply(fn,self,args) {
      if (self!==ops || !log.ready || log.notice) throw new Error("notify ordering");
      const result=Reflect.apply(fn,self,args);
      log.notice={args,result,after:log.read.length};
      return result;
    }
  });
  return log;
}`,{filename:"atomic-suspend-checks.js"});

function checkAssertions(log,plan,spec,path) {
  const offset=Number(plan.worker);
  assert.equal(log.checks.length,offset+spec.probes,path);
  for (const row of log.checks) {
    assert.equal(row.length,3,path);
    assert.equal(typeof row[2],"string",path);
  }
  if (plan.worker) assert.deepEqual([...log.checks[0]].slice(0,2),[plan.one,plan.one],path);
  for (let i=0;i<plan.counts;i++) {
    assert.deepEqual([...log.checks[offset+i]].slice(0,2),["timed-out","timed-out"],path);
  }
  if (plan.worker) assert.deepEqual([...log.checks.at(-1)].slice(0,2),[0,0],path);
}

function execute(test,harness,mode,schedule,host) {
  const {row,source}=test;
  const {path}=row;
  const spec=authenticate(test,harness),plan=planFor(spec);
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  requireBlocking(ctx,path);
  if (plan.worker) install.runInContext(ctx,limits)(host);
  for (const file of row.harness) {
    new Script(harness.get(file),{filename:file}).runInContext(ctx,limits);
  }
  const seen=schedule==="observed";
  const calls=seen && !plan.worker?instrument(ctx,plan):null;
  const log=seen?observes.runInContext(ctx,limits)(plan.worker):null;
  const body=(mode==="strict"?'"use strict";\n':"")+source;
  assert.equal(new Script(body,{filename:path}).runInContext(ctx,limits),undefined,path);
  const view=new Script(plan.name).runInContext(ctx,limits);
  const {one,zero,counts,worker}=plan;
  assert.equal(view.byteLength,plan.bytes,path);
  assert.equal(view.buffer.byteLength,plan.bytes,path);
  assert.deepEqual(Array.from(view),[zero,worker?one:zero,zero,zero],path);
  if (calls) verify(calls,plan,path,ctx,view);
  if (log) checkAssertions(log,plan,spec,path);
  if (!worker) return;
  return record=>{
    const expected=Array(counts).fill("timed-out");
    assert.equal(record.buffer,view.buffer,path);
    assert.deepEqual(record.reported,expected,path);
    assert.deepEqual(record.producers,Array(counts).fill(0),path);
    assert.equal(record.slept[0],100,path);
    assert.equal(record.slept.length,1+record.misses,path);
    assert.ok(record.slept.slice(1).every(n=>n===1),path);
    assert.deepEqual(record.entered,[{id:0,mode:schedule}],path);
    assert.deepEqual(record.completed,[{reports:counts,left:true}],path);
    assert.deepEqual(record.finished,[0],path);
    assert.deepEqual(record.exitCodes,[0],path);
    assert.deepEqual(record.stopped,[],path);
    assert.deepEqual(record.releases,[],path);
    if (log) {
      assert.equal(log.view,view,path);
      const {args,result}=log.sample;
      assert.equal(Object.getPrototypeOf(args[0]),Object.getPrototypeOf(view),path);
      assert.equal(args[0].length,1,path);
      assert.equal(args[0][0],zero,path);
      assert.notEqual(args[0].buffer,view.buffer,path);
      assert.deepEqual(Array.from(args).slice(1),[0,one],path);
      assert.equal(result,"not-equal",path);
      assert.deepEqual(Array.from(log.read),expected,path);
      assert.equal(log.notice.after,counts,path);
      assert.equal(log.notice.args.length,2,path);
      assert.equal(log.notice.args[0],view,path);
      assert.equal(log.notice.args[1],0,path);
      assert.equal(log.notice.result,0,path);
    }
  };
}

export function observeAtomicSuspend(cases,harness) {
  if (!cases.length) return 0;
  const files=new Set();
  const tests=cases.map(({row,profile,source})=>{
    const test={row,profile,source};
    authenticate(test,harness);
    for (const file of row.harness) files.add(file);
    return test;
  });
  const expected=tests.reduce((n,t)=>n+t.row.modes.length,0);
  const scripts=[...files].map(name=>[name,harness.get(name)]);
  const output=execFileSync(process.execPath,["--unhandled-rejections=strict",entry],{
    input:JSON.stringify({tests,scripts}),encoding:"utf8",stdio:"pipe",timeout:90000
  });
  const count=JSON.parse(output);
  assert.equal(count,expected);
  return count;
}

if (isMainThread && process.argv[1]===entry) {
  const {tests,scripts}=JSON.parse(readFileSync(0,"utf8"));
  const harness=new Map(scripts);
  let count=0;
  for (const test of tests) {
    const plan=planFor(authenticate(test,harness));
    for (const mode of test.row.modes) {
      for (const schedule of ["plain","observed"]) {
        try {
          if (plan.worker) {
            await withBlockingAgents(test.row.path,schedule,1,workerURL,identifyChild,
              host=>execute(test,harness,mode,schedule,host),true);
          } else execute(test,harness,mode,schedule,undefined);
        } catch (cause) {
          throw new Error(test.row.path+" "+mode+" "+schedule,{cause});
        }
      }
      count++;
    }
  }
  process.stdout.write(JSON.stringify(count)+"\n");
}
