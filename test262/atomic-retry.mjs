import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { literalProbes } from "./literal-probes.mjs";
import { withBlockingAgents } from "./atomic-blocking-channel.mjs";
import { authenticate, helpers, identifyChild, planFor } from "./atomic-retry-meta.mjs";

export { atomicRetryFor, validateAtomicRetry, atomicRetryProfile } from "./atomic-retry-meta.mjs";

const entry=fileURLToPath(import.meta.url);
const workerURL=new URL("./atomic-retry-worker.mjs",import.meta.url);
const limits={timeout:8000};

// Build main-realm methods with private, authenticated host closures.
// No host bridge is reachable through an exposed function constructor.
const install=new Script(`host => {
  const agent={};
  for (const method of ["start","broadcast","sleep","getReport"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-retry-install.js"});

const probe=new Script(`(big,idle,split,running,release)=>{
  "use strict";
  const ops=Atomics;
  const zero=big?0n:0,one=big?1n:1,total=big?2n:idle?1:2;
  const log={ops,proto:big?BigInt64Array.prototype:Int32Array.prototype,
    sab:SharedArrayBuffer.prototype,witnesses:[],ready:0,spins:[0,0],
    gaps:0,round:0,reads:0,misses:[0,0]};
  ops.load=new Proxy(ops.load,{
    apply(fn,self,args) {
      const value=Reflect.apply(fn,self,args);
      if (self!==ops || args.length!==2 || args[1]!==running || log.ready!==0) {
        throw new Error("readiness arguments");
      }
      if (!log.view) log.view=args[0];
      if (args[0]!==log.view) throw new Error("readiness view");
      if (Object.is(value,total)) log.ready++;
      else if (Object.is(value,zero) && log.spins[1]===0) log.spins[0]++;
      else if (!idle && Object.is(value,one)) log.spins[1]++;
      else throw new Error("readiness sequence");
      return value;
    }
  });
  ops.wait=new Proxy(ops.wait,{
    apply(fn,self,args) {
      const result=Reflect.apply(fn,self,args);
      log.witnesses.push({args,self,result,ready:log.ready});
      return result;
    }
  });
  const initial=idle?1:split?2:0;
  ops.notify=new Proxy(ops.notify,{
    apply(fn,self,args) {
      if (self!==ops || log.ready!==1 || args[0]!==log.view || log.reads!==log.round) {
        throw new Error("unexpected notification");
      }
      const value=Reflect.apply(fn,self,args);
      if (log.gaps<initial) {
        if (value!==0 || args[1]!==1+log.gaps*2 ||
            (idle ? args.length!==3 || args[2]!==1 : args.length!==2)) {
          throw new Error("unexpected gap");
        }
        log.gaps++;
        return value;
      }
      const i=log.round;
      if (idle || i>1) throw new Error("extra call");
      if (split) {
        if (args.length!==2 || args[1]!==2-i*2) throw new Error("split index");
      } else if (i===0 ? args.length!==3 || args[1]!==undefined || args[2]!==1 : args.length!==1) {
        throw new Error("default argument");
      }
      if (Object.is(value,0)) {
        log.misses[i]++;
        if (release && log.misses[i]===1) release(1-i);
      } else if (Object.is(value,1)) {
        log.round++;
      } else throw new Error("non-single release");
      return value;
    }
  });
  const agent=$262.agent;
  agent.getReport=new Proxy(agent.getReport,{
    apply(fn,self,args) {
      if (self!==agent || args.length!==0 || log.round!==log.reads+1) {
        throw new Error("report before notification");
      }
      const value=Reflect.apply(fn,self,args);
      if (value!=="ok") throw new Error("wrong report");
      log.reads++;
      return value;
    }
  });
  return log;
}`,{filename:"atomic-retry-operations.js"});

function inspectParent(ctx,path,spec,plan,mode,host) {
  const {big,idle,split,running,width,total,zero,one}=plan;
  const stagger=mode==="stagger";
  const log=probe.runInContext(ctx,limits)(big,idle,split,running,stagger?host.release:null);
  const checks=literalProbes(ctx,path);
  return record=>{
    const id=big?"i64a":"i32a";
    const view=new Script(id).runInContext(ctx,limits);
    assert.equal(log.view,view,path);
    assert.equal(log.ready,1,path);
    assert.equal(Object.getPrototypeOf(view),log.proto,path);
    assert.equal(view.buffer,record.buffer,path);
    assert.equal(Object.getPrototypeOf(view.buffer),log.sab,path);
    assert.equal(view.buffer.byteLength,plan.bytes,path);
    assert.equal(view.byteOffset,0,path);
    assert.deepEqual([...view],Array.from({length:width},(_,i)=>i===running?total:zero),path);
    assert.equal(log.witnesses.length,1,path);
    const temp=log.witnesses[0];
    assert.equal(temp.self,log.ops,path);
    assert.equal(temp.ready,0,path);
    assert.equal(temp.args.length,3,path);
    assert.equal(Object.getPrototypeOf(temp.args[0]),log.proto,path);
    assert.equal(temp.args[0].length,1,path);
    assert.equal(temp.args[0][0],zero,path);
    assert.notEqual(temp.args[0].buffer,view.buffer,path);
    assert.equal(Object.getPrototypeOf(temp.args[0].buffer),log.sab,path);
    assert.deepEqual([...temp.args].slice(1),[0,one],path);
    assert.equal(temp.result,"not-equal",path);
    assert.equal(log.gaps,idle?1:split?2:0,path);
    assert.equal(log.round,idle?0:2,path);
    assert.equal(log.reads,log.round,path);
    if (stagger) assert.ok(log.misses.every(n=>n>0),path);
    assert.deepEqual(record.releases,stagger?[1,0]:[],path);
    const prior=record.completed.map(w=>w.prior);
    if (idle) assert.deepEqual(prior,[zero],path);
    else assert.ok((prior[0]===zero && prior[1]===one) ||
      (prior[0]===one && prior[1]===zero),path);
    for (const w of record.completed) assert.equal(w.reports,idle?0:1,path);
    checks.same(total,"Reporting number of 'agents' equals the value of 'expected'");
    if (idle) {
      checks.same(0,"Atomics.notify(i32a, 1, 1) returns 0");
    } else {
      assert.equal(ctx.woken,1,path);
      if (split) {
        checks.same(0,"Atomics.notify("+id+", 1) returns 0");
        checks.same(0,"Atomics.notify("+id+", 3) returns 0");
      } else {
        assert.equal(ctx.i,2,path);
      }
      const args=split?[id+", 2",id+", 0"]:
        ["i32a, undefined, 1","i32a /*, default values used */"];
      for (const value of args) {
        checks.same(1,"Atomics.notify("+value+") returns 1");
        checks.same("ok",'$262.agent.getReport() returns "ok"');
      }
    }
    checks.finish(spec.probes+1);
  };
}

async function observe(test,harness,mode,schedule) {
  const {path}=test.row;
  const spec=authenticate(test,harness),plan=planFor(spec.kind);
  const {agents,idle,split,kind}=plan;
  assert.equal(agents,spec.child.length,path);
  await withBlockingAgents(path,schedule,agents,workerURL,identifyChild,host=>{
    const ctx=createContext({},{
      microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
    });
    install.runInContext(ctx,limits)(host);
    for (const name of helpers.keys()) {
      new Script(harness.get(name),{filename:name}).runInContext(ctx,limits);
    }
    const verify=schedule==="plain"?null:inspectParent(ctx,path,spec,plan,schedule,host);
    const source=(mode==="strict"?'"use strict";\n':"")+test.source;
    const result=new Script(source,{filename:path}).runInContext(ctx,limits);
    assert.equal(result,undefined,path);
    return record=>{
      assert.equal(record.buffer.byteLength,plan.bytes,path);
      assert.deepEqual(record.reported,idle?[]:["ok","ok"],path);
      if (idle) assert.deepEqual(record.producers,[],path);
      else if (split || schedule==="stagger") assert.deepEqual(record.producers,[1,0],path);
      else assert.deepEqual([...record.producers].sort(),[0,1],path);
      assert.deepEqual([...record.finished].sort(),idle?[0]:[0,1],path);
      const waits=Array(record.misses).fill(1);
      if (kind==="shared") waits.unshift(100);
      assert.deepEqual(record.slept,waits,path);
      verify?.(record);
    };
  });
}

export function observeAtomicRetry(cases,harness) {
  if (!cases.length) return 0;
  const tests=cases.map(({row,profile,source})=>{
    const test={row,profile,source};
    authenticate(test,harness);
    return test;
  });
  const expected=tests.reduce((n,t)=>n+t.row.modes.length,0);
  const scripts=[...helpers.keys()].map(name=>[name,harness.get(name)]);
  const count=execFileSync(process.execPath,["--unhandled-rejections=strict",entry],{
    input:JSON.stringify({tests,scripts}),encoding:"utf8",stdio:"pipe",timeout:90000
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
      for (const schedule of ["plain","observed",...(authenticate(test,harness).kind==="idle"?[]:["stagger"])]) {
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
