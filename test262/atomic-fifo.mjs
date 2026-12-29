import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { withBlockingAgents } from "./atomic-blocking-channel.mjs";
import { authenticate, helpers, identifyChild, planFor } from "./atomic-fifo-meta.mjs";

export { atomicFifoFor, validateAtomicFifo, atomicFifoProfile } from "./atomic-fifo-meta.mjs";

const entry=fileURLToPath(import.meta.url);
const workerURL=new URL("./atomic-fifo-worker.mjs",import.meta.url);
const limits={timeout:8000};

// Build main-realm methods with private, authenticated host closures.
// No host bridge is reachable through an exposed function constructor.
const install=new Script(`host => {
  const agent={};
  for (const method of ["start","broadcast","sleep","getReport"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-fifo-install.js"});

const inspect=new Script(`(big,spin,release)=>{
  const ops=Atomics,agent=$262.agent;
  const zero=big?0n:0,one=big?1n:1,total=big?3n:3;
  const log={ops,proto:big?BigInt64Array.prototype:Int32Array.prototype,
    sab:SharedArrayBuffer.prototype,sample:null,last:zero,ready:false,
    reads:[],checks:[],busy:false,stores:0,yields:0,empty:0,delivered:0};
  ops.load=new Proxy(ops.load,{
    apply(fn,self,args) {
      if (self!==ops || args.length!==2) throw new Error("load arity");
      if (!log.view) log.view=args[0];
      if (args[0]!==log.view) throw new Error("readiness view");
      const x=Reflect.apply(fn,self,args);
      if (!log.ready) {
        if (args[1]!==(spin?4:1) || x<log.last || x>total) throw new Error("readiness value");
        log.last=x;
        log.ready=Object.is(x,total);
      } else {
        if (spin || args[1]!==2 || log.busy || log.stores>=3 ||
            (x!==zero && x!==one)) throw new Error("lock polling");
        log.busy=x===one;
      }
      return x;
    }
  });
  ops.wait=new Proxy(ops.wait,{
    apply(fn,self,args) {
      if (self!==ops || log.sample || log.ready) throw new Error("extra wait");
      const result=Reflect.apply(fn,self,args);
      log.sample={args,result};
      return result;
    }
  });
  ops.store=new Proxy(ops.store,{
    apply(fn,self,args) {
      if (self!==ops || !log.ready || args.length!==3 || args[0]!==log.view || log.stores>=3) {
        throw new Error("store arity");
      }
      if (spin) {
        if (args[1]!==log.stores+1 || args[2]!==one || log.yields!==log.stores) {
          throw new Error("spin store");
        }
      } else {
        if (args[1]!==2 || args[2]!==zero || !log.busy || log.yields!==log.stores+1) {
          throw new Error("unlock");
        }
        log.busy=false;
      }
      const x=Reflect.apply(fn,self,args);
      if (x!==args[2]) throw new Error("store result");
      log.stores++;
      return x;
    }
  });
  agent.tryYield=new Proxy(agent.tryYield,{
    apply(fn,self,args) {
      if (self!==agent || args.length || log.reads.length!==log.yields+1 ||
          log.yields>=3 || log.stores!==log.yields+(spin?1:0)) throw new Error("yield order");
      log.yields++;
      return Reflect.apply(fn,self,args);
    }
  });
  ops.notify=new Proxy(ops.notify,{
    apply(fn,self,args) {
      if (self!==ops || args.length!==3 || args[0]!==log.view || args[1]!==0 || args[2]!==1 ||
          log.stores!==3 || log.yields!==3 || log.delivered>=3 ||
          log.reads.length!==3+log.delivered*(spin?1:2)) throw new Error("notify order");
      const x=Reflect.apply(fn,self,args);
      if (x===0) log.empty++;
      else if (x===1) {
        log.delivered++;
        if (release && log.delivered===1) release();
      } else throw new Error("notify result");
      return x;
    }
  });
  agent.getReport=new Proxy(agent.getReport,{
    apply(fn,self,args) {
      if (self!==agent || args.length) throw new Error("report arity");
      if (log.reads.length<3) {
        if (spin ? log.stores!==log.reads.length+1 : !log.busy) {
          throw new Error("admission order");
        }
      } else if (log.reads.length>=3+log.delivered*(spin?1:2)) {
        throw new Error("unearned report");
      }
      const x=Reflect.apply(fn,self,args);
      log.reads.push(x);
      return x;
    }
  });
  assert.sameValue=new Proxy(assert.sameValue,{
    apply(fn,self,args) {
      if (self!==assert || args.length!==3) throw new Error("assertion arguments");
      log.checks.push(args);
      return Reflect.apply(fn,self,args);
    }
  });
  return log;
}`,{filename:"atomic-fifo-observe.js"});

const comparison="Reporting number of 'agents' equals the value of 'expected'";
const joinCaption="notified.join('') returns waiterlist.join('')";
const signalCaption=i=>"Atomics.notify(i32a, WAIT_INDEX, 1) returns 1 ("+i+")";
const numberCaption=i=>'$262.agent.getReport() returns the value of `started['+i+']`';

function classify(plan,reads,error,prototype,path) {
  const first=reads.slice(0,3);
  assert.deepEqual([...first].sort(),["0","1","2"],path);
  if (plan.spin) assert.deepEqual(first,["0","1","2"],path);
  const tail=reads.slice(3),wake=[];
  if (plan.spin) wake.push(...tail);
  else {
    assert.equal(tail.length%2,0,path);
    for (let i=0;i<tail.length;i+=2) {
      assert.equal(tail[i],"ok",path);
      wake.push(tail[i+1]);
    }
  }
  const n=wake.length;
  assert.ok(n<=3 && wake.every(x=>first.includes(x)),path);
  assert.equal(new Set(wake).size,n,path);
  const wrong=wake.findIndex((x,i)=>x!==first[i]);
  let mismatch,verdict="success";
  if (plan.spin && n<3) {
    verdict="wrongCount";
    mismatch=[0,1,signalCaption(n)];
  } else if (wrong>=0) {
    if (plan.spin) {
      verdict="wrongJoin";
      mismatch=[wake.join(""),first.join(""),joinCaption];
    } else {
      assert.equal(wrong,n-1,path);
      verdict="wrongNumber";
      mismatch=[wake[wrong],first[wrong],numberCaption(wrong)];
    }
  } else {
    assert.equal(n,3,path);
  }
  if (mismatch) {
    const [actual,expected,caption]=mismatch;
    assert.ok(error && Object.getPrototypeOf(error)===prototype,path);
    const message=caption+" Expected SameValue(«"+JSON.stringify(actual)+
      "», «"+JSON.stringify(expected)+"») to be true";
    assert.equal(error.message,message,path);
  } else if (error!==undefined) throw error;
  return {n,first,wake,verdict};
}

function verifyProbe(log,ctx,path,plan,record,out) {
  const {big,spin,running,total,one,zero,name,width}=plan;
  const {n,first,wake,verdict}=out;
  const view=new Script(name).runInContext(ctx,limits);
  assert.equal(view,log.view,path);
  assert.equal(view.buffer,record.buffer,path);
  assert.equal(Object.getPrototypeOf(view),log.proto,path);
  assert.equal(Object.getPrototypeOf(view.buffer),log.sab,path);
  assert.equal(view.byteOffset,0,path);
  const contents=Array.from({length:width},(_,i)=>i===running?total:spin&&i?one:zero);
  assert.deepEqual([...view],contents,path);
  assert.equal(log.ready,true,path);
  assert.equal(log.last,total,path);
  const temp=log.sample;
  assert.equal(temp.args.length,3,path);
  assert.equal(Object.getPrototypeOf(temp.args[0]),log.proto,path);
  assert.equal(temp.args[0].length,1,path);
  assert.equal(temp.args[0][0],zero,path);
  assert.notEqual(temp.args[0].buffer,view.buffer,path);
  assert.equal(Object.getPrototypeOf(temp.args[0].buffer),log.sab,path);
  assert.deepEqual([...temp.args].slice(1),[0,one],path);
  assert.equal(temp.result,"not-equal",path);
  assert.equal(log.stores,3,path);
  assert.equal(log.yields,3,path);
  assert.equal(log.busy,false,path);
  assert.equal(log.delivered,n,path);
  assert.deepEqual([...log.reads],record.reported,path);
  const checks=[[total,total,comparison]];
  if (spin) {
    assert.deepEqual([...ctx.waiterlist],first,path);
    assert.deepEqual([...ctx.notified],wake,path);
    assert.equal(ctx.i,n,path);
    assert.equal(log.empty,n===3?0:1,path);
    for (let i=0;i<3;i++) checks.push([1,1,"Atomics.store(i32a, SPIN + "+i+", 1) returns 1"]);
    for (let i=0;i<n;i++) checks.push([1,1,signalCaption(i)]);
    if (n<3) checks.push([0,1,signalCaption(n)]);
    else checks.push([wake.join(""),first.join(""),joinCaption]);
  } else {
    assert.equal(ctx.i,verdict==="wrongNumber"?n-1:3,path);
    assert.equal(ctx.woken,1,path);
    assert.deepEqual([...new Script("started").runInContext(ctx,limits)],first,path);
    assert.ok(Number.isSafeInteger(log.empty) && log.empty>=0,path);
    for (let i=0;i<3;i++) checks.push([one,one,comparison]);
    for (let i=0;i<n;i++) {
      checks.push([1,1,"Atomics.notify("+name+", WAIT_INDEX, 1) returns 1, at index = "+i]);
      checks.push(["ok","ok",'$262.agent.getReport() returns "ok", at index = '+i]);
      checks.push([wake[i],first[i],numberCaption(i)]);
    }
  }
  assert.deepEqual(Array.from(log.checks,args=>[...args]),checks,path);
}

async function observe(test,harness,mode,schedule) {
  const {path}=test.row;
  const spec=authenticate(test,harness),plan=planFor(spec.kind);
  const {spin,big,bytes}=plan;
  assert.equal(spec.child.length,3,path);
  assert.equal(spec.probes,spin?7:9,path);
  let measured;
  await withBlockingAgents(path,schedule,3,workerURL,identifyChild,host=>{
    const ctx=createContext({},{
      microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
    });
    const reads=[];
    install.runInContext(ctx,limits)({
      ...host,
      getReport(...args) {
        const value=host.getReport(...args);
        if (value!==null) reads.push(value);
        return value;
      }
    });
    for (const name of helpers.keys()) {
      new Script(harness.get(name),{filename:name}).runInContext(ctx,limits);
    }
    const prototype=new Script("Test262Error.prototype").runInContext(ctx,limits);
    const release=spin && schedule==="late"?()=>host.release(0):null;
    const log=schedule==="plain"?null:inspect.runInContext(ctx,limits)(big,spin,release);
    const source=(mode==="strict"?'"use strict";\n':"")+test.source;
    const script=new Script(source,{filename:path});
    let failure,result;
    try { result=script.runInContext(ctx,limits); }
    catch (e) {
      if (!e || Object.getPrototypeOf(e)!==prototype) throw e;
      failure=e;
    }
    assert.equal(result,undefined,path);
    const out=classify(plan,reads,failure,prototype,path);
    const {n,first,wake,verdict}=out;
    if (n<3) host.interrupted(n);
    if (schedule==="gap") assert.ok(spin && n===0 && verdict==="wrongCount",path);
    if (schedule==="late") {
      if (spin) {
        assert.ok(verdict==="wrongJoin" || verdict==="wrongCount",path);
        if (n) assert.notEqual(wake[0],first[0],path);
      } else {
        assert.equal(n,1,path);
        assert.equal(verdict,"wrongNumber",path);
      }
    }
    return record=>{
      assert.equal(record.buffer.byteLength,bytes,path);
      assert.equal(record.entered.length,3,path);
      assert.equal(record.parked.length,3,path);
      assert.equal(record.finished.length,n,path);
      assert.equal(record.stopped.length,3-n,path);
      assert.deepEqual(record.reported,reads,path);
      assert.deepEqual(record.unread,[],path);
      assert.deepEqual([...record.finished].sort(),wake.map(Number).sort(),path);
      assert.deepEqual([...record.finished,...record.stopped].sort(),[0,1,2],path);
      assert.deepEqual(record.producers,first.map(Number).concat(
        wake.flatMap(s=>spin?[Number(s)]:[Number(s),Number(s)])),path);
      const prior=[];
      for (const i of [0,1,2]) {
        const mark=record.entered[i];
        assert.equal(mark.firstTicket,first.indexOf(String(i)),path);
        assert.equal(record.parked[i].held,schedule==="gap" ||
          (schedule==="late" && mark.firstTicket===0),path);
        if (log) {
          prior.push(mark.prior);
          assert.ok(Number.isSafeInteger(mark.spins) && mark.spins>=0,path);
        }
        const finished=record.finished.includes(i);
        assert.equal(record.exitCodes[i],finished?0:1,path);
        if (finished) assert.deepEqual(record.completed[i],{left:true,reports:spin?2:3},path);
        else assert.equal(record.completed[i],undefined,path);
      }
      assert.deepEqual(record.releases,release && n?[0]:[],path);
      assert.equal(record.slept.filter(ms=>ms===1).length,record.misses,path);
      assert.deepEqual(record.slept.filter(ms=>ms!==1),[100,100,100],path);
      if (log) {
        assert.deepEqual(prior.sort(),big?[0n,1n,2n]:[0,1,2],path);
        verifyProbe(log,ctx,path,plan,record,out);
      }
      const checks=spin?(n<3?4+n:7):3*n;
      if (verdict==="success") assert.equal(checks,spec.probes,path);
      measured={path,mode,schedule,checks,first,wake,verdict,empty:log?.empty,
        exited:record.finished.length,stopped:record.stopped.length};
    };
  },"fifo");
  assert.ok(measured,path);
  return measured;
}

export function observeAtomicFifo(cases,harness) {
  if (!cases.length) return 0;
  const tests=cases.map(({row,profile,source})=>{
    const test={row,profile,source};
    authenticate(test,harness);
    return test;
  });
  const expected=tests.reduce((n,t)=>n+t.row.modes.length,0);
  const scripts=[...helpers.keys()].map(name=>[name,harness.get(name)]);
  const output=execFileSync(process.execPath,["--unhandled-rejections=strict",entry],{
    input:JSON.stringify({tests,scripts}),encoding:"utf8",stdio:"pipe",timeout:90000
  });
  const rows=JSON.parse(output);
  assert.equal(rows.length,tests.reduce((count,t)=>count+t.row.modes.length*
    (planFor(authenticate(t,harness).kind).spin?4:3),0));
  for (const row of rows) {
    if (["plain","observed"].includes(row.schedule) && row.verdict!=="success") {
      process.stderr.write("Measured FIFO registration failure "+JSON.stringify(row)+"\n");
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
      for (const schedule of ["plain","observed","late",...(planFor(authenticate(test,harness).kind).spin?["gap"]:[])]) {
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
