import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { withBlockingAgents } from "./atomic-blocking-channel.mjs";
import { authenticate, helpers, identifyChild, planFor } from "./atomic-signal-meta.mjs";

export { atomicSignalFor, validateAtomicSignal, atomicSignalProfile } from "./atomic-signal-meta.mjs";

const entry=fileURLToPath(import.meta.url);
const workerURL=new URL("./atomic-signal-worker.mjs",import.meta.url);
const limits={timeout:13000};

// Build main-realm methods with private, authenticated host closures.
// No host bridge is reachable through an exposed function constructor.
const install=new Script(`host => {
  const agent={};
  for (const method of ["start","broadcast","sleep","getReport"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-signal-install.js"});

const inspect=new Script(`big=>{
  const ops=Atomics, proto=big?BigInt64Array.prototype:Int32Array.prototype;
  const agent=$262.agent, sab=SharedArrayBuffer.prototype;
  const zero=big?0n:0,one=big?1n:1;
  const log={ops,proto,sab,checks:[],observed:[],yields:0,reads:[],ready:false,misses:0};
  ops.wait=new Proxy(ops.wait,{
    apply(fn,self,args) {
      if (self!==ops || log.sample || log.view) throw new Error("capability probe");
      const result=Reflect.apply(fn,self,args);
      log.sample={args,result};
      return result;
    }
  });
  ops.load=new Proxy(ops.load,{
    apply(fn,self,args) {
      if (!log.sample || self!==ops || args.length!==2 || args[1]!==1 || log.ready) {
        throw new Error("poll after readiness");
      }
      if (!log.view) log.view=args[0];
      if (log.view!==args[0]) throw new Error("changed polling view");
      const value=Reflect.apply(fn,self,args);
      if (Object.is(value,one)) log.ready=true;
      else if (Object.is(value,zero)) ++log.misses;
      else throw new Error("unexpected poll value");
      return value;
    }
  });
  ops.notify=new Proxy(ops.notify,{
    apply(fn,self,args) {
      if (self!==ops || args[0]!==log.view || !log.ready || log.yields!==1) {
        throw new Error("notification order");
      }
      const value=Reflect.apply(fn,self,args);
      log.observed.push(["notify",...args.slice(1),value]);
      return value;
    }
  });
  agent.tryYield=new Proxy(agent.tryYield,{
    apply(fn,self,args) {
      if (!log.ready || args.length || log.yields) throw new Error("yield order");
      ++log.yields;
      return Reflect.apply(fn,self,args);
    }
  });
  agent.getReport=new Proxy(agent.getReport,{
    apply(fn,self,args) {
      if (!log.ready || args.length || log.yields!==1) throw new Error("mailbox");
      const text=Reflect.apply(fn,self,args);
      log.observed.push(["read",text]);
      return text;
    }
  });
  assert.sameValue=new Proxy(assert.sameValue,{
    apply(fn,self,args) {
      log.checks.push(["same",...args]);
      return Reflect.apply(fn,self,args);
    }
  });
  globalThis.assert=new Proxy(assert,{
    apply(fn,self,args) {
      log.checks.push(["truth",...args]);
      return Reflect.apply(fn,self,args);
    }
  });
  return log;
}`,{filename:"atomic-signal-probe.js"});

const comparison="Reporting number of 'agents' equals the value of 'expected'";
const lapseCaption="The result of `(lapse < TIMEOUT)` is true";
const reportCaption='$262.agent.getReport() returns "ok"';
function signalCaption({name,kind},n) {
  return "Atomics.notify("+name+", 0"+(kind==="renotify"?", 1":"")+") returns "+n;
}

function classify(plan,reads,exception,path) {
  if (!reads.length) {
    assert.ok(exception,path);
    assert.equal(exception.message,signalCaption(plan,1)+" Expected SameValue(«0», «1») to be true",path);
    return "missed";
  }
  if (plan.clock) {
    const lapse=Number(reads[0]);
    assert.ok(Number.isFinite(lapse) && lapse>=0,path);
    assert.equal(String(lapse),reads[0],path);
    if (!(lapse<plan.timeout)) {
      assert.equal(reads.length,1,path);
      assert.ok(exception,path);
      assert.equal(exception.message,lapseCaption,path);
      return "delayed";
    }
  }
  if (exception) throw exception;
  assert.equal(reads.length,plan.clock?2:1,path);
  assert.equal(reads.at(-1),"ok",path);
  return "done";
}

function verifyProbe(log,view,plan,observations,verdict,path) {
  const {kind,one,zero,clock}=plan;
  assert.equal(view,log.view,path);
  assert.equal(Object.getPrototypeOf(view),log.proto,path);
  assert.equal(Object.getPrototypeOf(view.buffer),log.sab,path);
  assert.equal(log.ready,true,path);
  assert.equal(log.yields,1,path);
  const {args,result}=log.sample;
  assert.equal(Object.getPrototypeOf(args[0]),log.proto,path);
  assert.equal(Object.getPrototypeOf(args[0].buffer),log.sab,path);
  assert.notEqual(args[0].buffer,view.buffer,path);
  assert.equal(args[0].length,1,path);
  assert.equal(args[0][0],zero,path);
  assert.deepEqual(Array.from(args).slice(1),[0,one],path);
  assert.equal(result,"not-equal",path);
  const amount=verdict==="missed"?0:1;
  const pulse=n=>["notify",0,...(kind==="renotify"?[1]:[]),n];
  const order=[pulse(amount)];
  const checks=[["same",one,one,comparison],["same",amount,1,signalCaption(plan,1)]];
  if (amount===1) {
    const later=()=>{
      order.push(pulse(0));
      checks.push(["same",0,0,signalCaption(plan,0)]);
    };
    if (kind==="absent") later();
    if (clock) {
      order.push(["read",observations[0]]);
      checks.push(["truth",verdict==="done",lapseCaption]);
    }
    if (verdict==="done") {
      order.push(["read","ok"]);
      checks.push(["same","ok","ok",reportCaption]);
    }
    if (kind==="renotify") later();
  }
  assert.deepEqual(Array.from(log.observed,row=>[...row]),order,path);
  assert.deepEqual(Array.from(log.checks,row=>[...row]),checks,path);
}

async function observe(test,harness,mode,schedule) {
  const {path}=test.row;
  const spec=authenticate(test,harness),plan=planFor(spec.kind);
  const {big,clock,bytes,one,zero,name,width}=plan;
  assert.equal(spec.child.length,1,path);
  assert.equal(spec.probes,3,path);
  let measured;
  await withBlockingAgents(path,schedule,1,workerURL,identifyChild,host=>{
    const ctx=createContext({},{
      microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
    });
    const reads=[];
    install.runInContext(ctx,limits)({
      ...host,
      getReport(...args) {
        const output=host.getReport(...args);
        if (output!==null) reads.push(output);
        return output;
      }
    });
    for (const name of helpers.keys()) {
      new Script(harness.get(name),{filename:name}).runInContext(ctx,limits);
    }
    const prototype=new Script("Test262Error.prototype").runInContext(ctx,limits);
    const log=schedule==="plain"?null:inspect.runInContext(ctx,limits)(big);
    const source=(mode==="strict"?'"use strict";\n':"")+test.source;
    const script=new Script(source,{filename:path});
    let failure,result;
    try { result=script.runInContext(ctx,limits); }
    catch (e) {
      if (!e || Object.getPrototypeOf(e)!==prototype) throw e;
      failure=e;
    }
    assert.equal(result,undefined,path);
    const verdict=classify(plan,reads,failure,path);
    if (schedule==="late") assert.equal(verdict,"missed",path);
    const unread=[];
    if (schedule==="late") {
      // The instrumented worker is stopped at the admission boundary.
      // No timeout result is inferred and its native wait is never entered.
      host.interrupted(0);
    } else if (verdict==="missed") {
      // A zero count alone cannot distinguish a late worker from an
      // expired wait in an uncontrolled trial.
      throw new Error(path+" uncontrolled miss without registration evidence");
    } else if (verdict==="delayed") {
      // Drain the remaining report outside the Script after the throw.
      const gap=new Int32Array(new SharedArrayBuffer(4));
      for (;;) {
        const pending=host.getReport();
        if (pending!==null) { unread.push(pending); break; }
        Atomics.wait(gap,0,0,1);
      }
      assert.deepEqual(unread,["ok"],path);
    }
    return record=>{
      const view=new Script(name).runInContext(ctx,limits);
      assert.equal(view.buffer,record.buffer,path);
      assert.equal(view.byteOffset,0,path);
      assert.equal(view.buffer.byteLength,bytes,path);
      const final=Array.from({length:width},(_,i)=>i===1?one:zero);
      assert.deepEqual([...view],final,path);
      assert.deepEqual(record.releases,[],path);
      assert.deepEqual(record.entered,[{mode:schedule,id:0}],path);
      assert.deepEqual(record.reported,[...reads,...unread],path);
      assert.deepEqual(record.producers,Array(record.reported.length).fill(0),path);
      assert.equal(record.slept[0],100,path);
      assert.ok(record.slept.slice(1).every(n=>n===1),path);
      if (verdict!=="delayed") assert.equal(record.misses,record.slept.length-1,path);
      else assert.ok(record.misses>=record.slept.length-1,path);
      if (schedule==="late") {
        assert.deepEqual(record.exitCodes,[1],path);
        assert.deepEqual(record.stopped,[0],path);
        assert.deepEqual(record.finished,[],path);
        assert.deepEqual(record.completed,[],path);
        assert.deepEqual(record.unread,[],path);
        assert.equal(record.misses,0,path);
      } else {
        assert.deepEqual(record.exitCodes,[0],path);
        assert.deepEqual(record.stopped,[],path);
        assert.deepEqual(record.finished,[0],path);
        const [{left,reports,stamps}]=record.completed;
        assert.ok(left,path);
        assert.deepEqual(reports,record.reported,path);
        if (clock) {
          assert.equal(stamps.length,2,path);
          assert.equal(Number(reads[0]),stamps[1]-stamps[0],path);
        } else assert.deepEqual(stamps,[],path);
      }
      if (log) verifyProbe(log,view,plan,reads,verdict,path);
      measured={path,mode,schedule,verdict,reads,unread};
    };
  },true);
  assert.ok(measured,path);
  return measured;
}

export function observeAtomicSignal(cases,harness) {
  if (!cases.length) return 0;
  const tests=cases.map(({row,profile,source})=>{
    const test={row,profile,source};
    authenticate(test,harness);
    return test;
  });
  const expected=tests.reduce((n,t)=>n+t.row.modes.length,0);
  const scripts=[...helpers.keys()].map(name=>[name,harness.get(name)]);
  const output=execFileSync(process.execPath,["--unhandled-rejections=strict",entry],{
    input:JSON.stringify({tests,scripts}),encoding:"utf8",stdio:"pipe",timeout:150000
  });
  const rows=JSON.parse(output);
  assert.equal(rows.length,expected*3);
  for (const row of rows) {
    if (["plain","observed"].includes(row.schedule) && row.verdict!=="done") {
      process.stderr.write("Measured synchronous wait diagnostic "+JSON.stringify(row)+"\n");
    }
  }
  return expected;
}

if (isMainThread && process.argv[1]===entry) {
  const {tests,scripts}=JSON.parse(readFileSync(0,"utf8"));
  const harness=new Map(scripts);
  const rows=[];
  for (const test of tests) {
    authenticate(test,harness);
    for (const mode of test.row.modes) {
      for (const schedule of ["plain","observed","late"]) {
        try { rows.push(await observe(test,harness,mode,schedule)); }
        catch (error) {
          const label=test.row.path+" "+mode+" "+schedule;
          throw new Error(label,{cause:error});
        }
      }
    }
  }
  process.stdout.write(JSON.stringify(rows)+"\n");
}
