import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { withBlockingAgents } from "./atomic-blocking-channel.mjs";
import { authenticate, identifyChild, planFor } from "./atomic-timeout-meta.mjs";
export { validateAtomicTimeout2023 } from "./atomic-timeout-meta.mjs";

const entry=fileURLToPath(import.meta.url);
const workerURL=new URL("./atomic-timeout-worker.mjs",import.meta.url);
import { limits, requireBlocking } from "./atomic-suspend-probe.mjs";
import { inspect, verify } from "./atomic-timeout-probe.mjs";
const install=new Script(`host => {
  const agent={};
  for (const method of ["start","broadcast","sleep","getReport"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-timeout-install.js"});

function execute(test,harness,mode,schedule,host) {
  const {row,source}=test;
  const {path}=row;
  const plan=planFor(authenticate(test,harness));
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  requireBlocking(ctx,path);
  const {agents,count,nap,caption}=plan;
  const ids=Array.from({length:agents},(_,i)=>i);
  const reads=[];
  let sleeps=0;
  const delay=new Int32Array(new SharedArrayBuffer(4));
  install.runInContext(ctx,limits)({
    start:host.start,broadcast:host.broadcast,
    sleep(ms) {
      assert.equal(arguments.length,1,path);
      if (ms===1000) {
        assert.ok(nap && sleeps===0 && !reads.length,path);
        sleeps++;
        assert.equal(Atomics.wait(delay,0,0,ms),"timed-out",path);
      } else host.sleep(ms);
    },
    getReport() {
      assert.equal(arguments.length,0,path);
      assert.equal(sleeps,nap?1:0,path);
      const text=host.getReport();
      if (text!==null) reads.push(text);
      return text;
    }
  });
  for (const file of row.harness) {
    new Script(harness.get(file),{filename:file}).runInContext(ctx,limits);
  }
  const errorPrototype=ctx.Test262Error.prototype;
  const late=schedule==="late";
  const release=late?()=>ids.forEach(id=>host.release(id)):null;
  const log=schedule==="plain"?null:inspect(ctx,plan,release);
  const body=(mode==="strict"?'"use strict";\n':"")+source;
  let failure;
  try {
    const completion=new Script(body,{filename:path}).runInContext(ctx,limits);
    assert.equal(completion,undefined,path);
  } catch (error) {
    if (!error || Object.getPrototypeOf(error)!==errorPrototype) throw error;
    failure=error;
  }
  // A failed comparison consumes no mail. Drain the private host channel
  // separately, preserving the precise read count of the original Script.
  assert.equal(reads.length,failure?0:agents,path);
  assert.equal(sleeps,!failure && nap?1:0,path);
  const delivered=reads.slice();
  let misses=0;
  while (delivered.length<agents) {
    const msg=host.getReport();
    if (msg===null) {
      Atomics.wait(delay,0,0,1);
      misses++;
    } else delivered.push(msg);
  }
  const hits=delivered.filter(x=>x==="ok").length;
  assert.ok(hits<=count,path);
  if (late) assert.equal(hits,0,path);
  const sorted=ids.map(i=>i<hits?"ok":"timed-out");
  assert.deepEqual(delivered.slice().sort(),sorted,path);
  if (hits<count) {
    const text=caption+" Expected SameValue(«"+hits+"», «"+count+"») to be true";
    assert.equal(failure?.message,text,path);
  } else {
    assert.equal(failure,undefined,path);
    if (count) {
      const reports=new Script("reports").runInContext(ctx,limits);
      assert.ok(Array.isArray(reports),path);
      assert.deepEqual([...reports],sorted,path);
    } else assert.deepEqual(reads,sorted,path);
  }
  if (agents===3) assert.equal(ctx.i,3,path);
  const view=new Script("i32a").runInContext(ctx,limits);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.byteLength,16,path);
  assert.equal(view.buffer.byteLength,16,path);
  assert.deepEqual([...view],[0,agents,0,0],path);
  if (log) verify(path,plan,view,reads,hits,log,failure);
  return record=>{
    assert.equal(record.buffer,view.buffer,path);
    assert.equal(record.slept[0],100,path);
    assert.equal(record.slept.length-1+misses,record.misses,path);
    assert.ok(record.slept.slice(1).every(n=>n===1),path);
    assert.deepEqual(record.entered,ids.map(id=>({id,mode:schedule})),path);
    assert.deepEqual(record.reported,delivered,path);
    assert.deepEqual(record.producers.slice().sort(),ids,path);
    assert.equal(record.completed.length,agents,path);
    for (let i=0;i<agents;i++) {
      const report=record.completed[record.producers[i]];
      assert.equal(report.left,true,path);
      assert.equal(report.status,delivered[i],path);
    }
    if (log) assert.deepEqual(record.completed.map(x=>x.previous).sort(),ids,path);
    assert.deepEqual(record.finished.slice().sort(),ids,path);
    assert.deepEqual(record.exitCodes,ids.map(()=>0),path);
    assert.deepEqual(record.stopped,[],path);
    assert.deepEqual(record.releases,late?ids:[],path);
    assert.deepEqual(record.unread,[],path);
  };
}

export function observeAtomicTimeout2023(cases,harness) {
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
    input:JSON.stringify({tests,scripts}),encoding:"utf8",stdio:"pipe",timeout:150000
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
    authenticate(test,harness);
    for (const mode of test.row.modes) {
      const {agents,count:amount}=planFor(authenticate(test,harness));
      for (const schedule of amount?["plain","observed","late"]:["plain","observed"]) {
        try {
          await withBlockingAgents(test.row.path,schedule,agents,workerURL,identifyChild,
              host=>execute(test,harness,mode,schedule,host),true);
        } catch (cause) {
          throw new Error(test.row.path+" "+mode+" "+schedule,{cause});
        }
      }
      count++;
    }
  }
  process.stdout.write(JSON.stringify(count)+"\n");
}
