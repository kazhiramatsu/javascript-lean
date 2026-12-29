import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { withBlockingAgents } from "./atomic-blocking-channel.mjs";
import { authenticate, helpers, identifyChild, planFor } from "./atomic-batch-meta.mjs";

export { atomicBatchFor, validateAtomicBatch, atomicBatchProfile } from "./atomic-batch-meta.mjs";

const entry=fileURLToPath(import.meta.url);
const workerURL=new URL("./atomic-batch-worker.mjs",import.meta.url);
const limits={timeout:8000};

// Build main-realm methods with private, authenticated host closures.
// No host bridge is reachable through an exposed function constructor.
const install=new Script(`host => {
  const agent={};
  for (const method of ["start","broadcast","sleep","getReport"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-batch-install.js"});

const probe=new Script(`(big,running,total)=>{
  "use strict";
  const ops=Atomics,agent=$262.agent;
  const log={ops,proto:big?BigInt64Array.prototype:Int32Array.prototype,
    sab:SharedArrayBuffer.prototype,witnesses:[],ready:false,last:big?0n:0,
    notice:null,reads:[],checks:[],sleeps:0};
  ops.load=new Proxy(ops.load,{
    apply(fn,self,args) {
      if (self!==ops || args.length!==2 || args[1]!==running || log.ready) {
        throw new Error("readiness input");
      }
      if (!log.view) log.view=args[0];
      if (args[0]!==log.view) throw new Error("readiness view");
      const value=Reflect.apply(fn,self,args);
      if (value<log.last || value>total) throw new Error("readiness sequence");
      log.last=value;
      log.ready=Object.is(value,total);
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
  agent.tryYield=new Proxy(agent.tryYield,{
    apply(fn,self,args) {
      if (self!==agent || args.length!==0 || !log.ready || log.notice || log.sleeps++) {
        throw new Error("tryYield order");
      }
      return Reflect.apply(fn,self,args);
    }
  });
  ops.notify=new Proxy(ops.notify,{
    apply(fn,self,args) {
      if (self!==ops || log.sleeps!==1 || log.notice || args[0]!==log.view ||
            log.reads.length || log.checks.length!==1) throw new Error("notification order");
      const result=Reflect.apply(fn,self,args);
      log.notice={args,result};
      return result;
    }
  });
  agent.getReport=new Proxy(agent.getReport,{
    apply(fn,self,args) {
      if (self!==agent || args.length || !log.notice ||
          log.notice.result!==Number(total) || log.checks.length<2) {
        throw new Error("report before a complete notification");
      }
      const value=Reflect.apply(fn,self,args);
      log.reads.push(value);
      return value;
    }
  });
  assert.sameValue=new Proxy(assert.sameValue,{
    apply(fn,self,args) {
      if (self!==assert || args.length!==3) throw new Error("assertion inputs");
      log.checks.push(args);
      return Reflect.apply(fn,self,args);
    }
  });
  return log;
}`,{filename:"atomic-batch-operations.js"});

function inspectParent(ctx,path,plan) {
  const {big,running,total,zero,one,width,name,caption,notify,messages,agents}=plan;
  const log=probe.runInContext(ctx,limits)(big,running,total);
  return (record,n)=>{
    const view=new Script(name).runInContext(ctx,limits);
    assert.equal(log.view,view,path);
    assert.equal(log.ready,true,path);
    assert.equal(log.sleeps,1,path);
    assert.equal(log.last,total,path);
    assert.equal(Object.getPrototypeOf(view),log.proto,path);
    assert.equal(view.buffer,record.buffer,path);
    assert.equal(Object.getPrototypeOf(view.buffer),log.sab,path);
    assert.equal(view.buffer.byteLength,plan.bytes,path);
    assert.equal(view.byteOffset,0,path);
    assert.deepEqual([...view],Array.from({length:width},(_,i)=>i===running?total:zero),path);
    assert.equal(log.witnesses.length,1,path);
    const temp=log.witnesses[0];
    assert.equal(temp.self,log.ops,path);
    assert.equal(temp.ready,false,path);
    assert.equal(temp.args.length,3,path);
    assert.equal(Object.getPrototypeOf(temp.args[0]),log.proto,path);
    assert.equal(temp.args[0].length,1,path);
    assert.equal(temp.args[0][0],zero,path);
    assert.notEqual(temp.args[0].buffer,view.buffer,path);
    assert.equal(Object.getPrototypeOf(temp.args[0].buffer),log.sab,path);
    assert.deepEqual([...temp.args].slice(1),[0,one],path);
    assert.equal(temp.result,"not-equal",path);
    assert.equal(log.notice.result,n,path);
    assert.deepEqual([...log.notice.args].slice(1),notify,path);
    assert.deepEqual([...log.reads],record.reported,path);
    const checks=[[total,total,"Reporting number of 'agents' equals the value of 'expected'"],
      [n,agents,caption]];
    if (n===agents) {
      for (const [i,value] of messages.entries()) {
        const title=plan.nan?'$262.agent.getReport() returns "ok"':
          'The value of reports['+(plan.common?"i":i)+'] is "'+value+'"';
        checks.push([value,value,title]);
      }
      if (plan.labels || plan.mixed) {
        const arr=new Script("reports").runInContext(ctx,limits);
        assert.deepEqual([...arr],messages,path);
      }
    }
    if (plan.labels || plan.common || (plan.mixed && n===agents)) {
      assert.equal(ctx.i,agents,path);
    } else {
      assert.equal(ctx.i,undefined,path);
    }
    assert.deepEqual(Array.from(log.checks,args=>[...args]),checks,path);
  };
}

function identifyFailure(error,prototype,plan) {
  if (!error || Object.getPrototypeOf(error)!==prototype) throw error;
  for (let n=0;n<plan.agents;n++) {
    const text=plan.caption+" Expected SameValue(«"+n+"», «"+plan.agents+"») to be true";
    if (error.message===text) return n;
  }
  throw error;
}

async function observe(test,harness,mode,schedule) {
  const {path}=test.row;
  const spec=authenticate(test,harness),plan=planFor(spec.kind);
  const {agents,messages,big}=plan;
  assert.equal(agents,spec.child.length,path);
  assert.equal(spec.probes,agents+1,path);
  let measured;
  await withBlockingAgents(path,schedule,agents,workerURL,identifyChild,host=>{
    const ctx=createContext({},{
      microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
    });
    install.runInContext(ctx,limits)(host);
    for (const name of helpers.keys()) {
      new Script(harness.get(name),{filename:name}).runInContext(ctx,limits);
    }
    const prototype=new Script("Test262Error.prototype").runInContext(ctx,limits);
    const verify=schedule==="plain"?null:inspectParent(ctx,path,plan);
    const source=(mode==="strict"?'"use strict";\n':"")+test.source;
    const script=new Script(source,{filename:path});
    let n=agents,result;
    try { result=script.runInContext(ctx,limits); }
    catch (error) {
      n=identifyFailure(error,prototype,plan);
      host.interrupted(n);
    }
    assert.equal(result,undefined,path);
    if (schedule==="late") assert.ok(n<agents,path);
    return record=>{
      assert.equal(record.buffer.byteLength,plan.bytes,path);
      assert.equal(record.finished.length,n,path);
      assert.equal(record.stopped.length,agents-n,path);
      const ids=Array.from({length:agents},(_,i)=>i);
      assert.deepEqual([...record.finished,...record.stopped].sort(),ids,path);
      assert.deepEqual(record.exitCodes,ids.map(id=>record.finished.includes(id)?0:1),path);
      assert.equal(record.entered.length,agents,path);
      const prior=[];
      for (const id of ids) {
        const mark=record.entered[id];
        if (!verify) assert.deepEqual(mark,{plain:true},path);
        else {
          assert.equal(mark.held,schedule==="late" && id===agents-1,path);
          if (mark.held) assert.ok(record.stopped.includes(id),path);
          prior.push(mark.prior);
        }
        if (record.finished.includes(id)) {
          assert.deepEqual(record.completed[id],{left:true,reports:1},path);
        } else {
          assert.equal(record.completed[id],undefined,path);
        }
      }
      if (verify) assert.deepEqual(prior.sort(),ids.map(i=>big?BigInt(i):i),path);
      assert.deepEqual(record.slept,[100,...Array(record.misses).fill(1)],path);
      assert.deepEqual(record.releases,[],path);
      if (n===agents) {
        assert.deepEqual(record.unread,[],path);
        assert.deepEqual([...record.producers].sort(),ids,path);
        assert.deepEqual(record.reported,record.producers.map(id=>messages[id]),path);
      } else {
        assert.equal(record.misses,0,path);
        assert.deepEqual(record.reported,[],path);
        assert.deepEqual(record.producers,[],path);
        assert.equal(record.unread.length,n,path);
        for (const item of record.unread) assert.equal(item.text,messages[item.id],path);
      }
      verify?.(record,n);
      measured={path,mode,schedule,n,agents,checks:n===agents?spec.probes:1,
        consumed:record.reported.length,unread:record.unread.length,
        exited:record.finished.length,stopped:record.stopped.length};
    };
  },true);
  assert.ok(measured,path);
  return measured;
}

export function observeAtomicBatch(cases,harness) {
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
  assert.equal(rows.length,expected*3);
  for (const row of rows) {
    if (row.schedule!=="late" && row.n<row.agents) {
      process.stderr.write("Measured batch registration failure "+JSON.stringify(row)+"\n");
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
