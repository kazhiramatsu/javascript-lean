import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { withBlockingAgents } from "./atomic-blocking-channel.mjs";
import { authenticate, identifyChild, planFor } from "./atomic-watch-meta.mjs";
export { validateAtomicWatch2023 } from "./atomic-watch-meta.mjs";

const entry=fileURLToPath(import.meta.url);
const workerURL=new URL("./atomic-watch-worker.mjs",import.meta.url);
import { limits, requireBlocking } from "./atomic-suspend-probe.mjs";
import { inspect, verify, before, after, wrongMark } from "./atomic-watch-probe.mjs";
const install=new Script(`host => {
  const agent={};
  for (const method of ["start","broadcast","sleep","getReport"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-watch-install.js"});

function execute(test,harness,mode,schedule,host) {
  const {row,source}=test;
  const {path}=row;
  const plan=planFor(authenticate(test,harness));
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  requireBlocking(ctx,path);
  const {name,bytes,zero,one,four,caption}=plan;
  const ids=[0,1,2,3];
  const reads=[],staged=[];
  const delay=new Int32Array(new SharedArrayBuffer(4));
  let misses=0;
  function nextMail() {
    for (;;) {
      const item=host.getReport();
      if (item!==null) return item;
      Atomics.wait(delay,0,0,1);
      misses++;
    }
  }
  install.runInContext(ctx,limits)({
    start:host.start,broadcast:host.broadcast,sleep:host.sleep,
    getReport() {
      assert.equal(arguments.length,0,path);
      const text=staged.length?staged.shift():host.getReport();
      if (text!==null) reads.push(text);
      return text;
    }
  });
  for (const file of row.harness) {
    new Script(harness.get(file),{filename:file}).runInContext(ctx,limits);
  }
  const errorPrototype=ctx.Test262Error.prototype;
  function released(n) {
    if (schedule==="late") for (let i=0;i<3;i++) host.release(i);
    if (schedule==="afterStore" && n<3) host.release(3);
  }
  function beforeStore() {
    // An auxiliary scheduler can delay the original store until W has
    // been published. Buffer the messages in ticket order. The source
    // still calls getReport exactly five times *after* its store.
    if (schedule==="beforeStore") {
      while (staged.length<5) {
        const text=nextMail();
        staged.push(text);
        if (text===before) break;
      }
      assert.equal(staged.at(-1),before,path);
      assert.equal(reads.length,0,path);
    }
  }
  function afterStore() {
    if (schedule==="afterStore") host.release(3);
  }
  const log=schedule==="plain"?null:inspect(ctx,plan,released,beforeStore,afterStore);
  const body=(mode==="strict"?'"use strict";\n':"")+source;
  let failure;
  try {
    const completion=new Script(body,{filename:path}).runInContext(ctx,limits);
    assert.equal(completion,undefined,path);
  } catch (error) {
    if (!error || Object.getPrototypeOf(error)!==errorPrototype) throw error;
    failure=error;
  }
  assert.equal(staged.length,0,path);
  const short=reads.length===0;
  let hits=3;
  if (short) {
    const messages=[0,1,2].map(n=>caption+" Expected SameValue(«"+n+"», «3») to be true");
    hits=messages.indexOf(failure?.message);
    if (hits<0) throw failure??new Error(path+" missing assertion error");
  } else assert.equal(reads.length,5,path);
  if (schedule==="late") assert.equal(hits,0,path);
  const delivered=reads.slice();
  if (short) {
    // Only an authenticated count failure permits this branch. Observe
    // already-woken A agents and both B messages separately, then close
    // the remaining indefinite waiters without signalling data locations.
    while (delivered.length<hits+2) delivered.push(nextMail());
    host.interrupted(hits+1);
  }
  const mark=delivered.find(text=>text===before || text===after);
  assert.ok(mark===before || mark===after,path);
  const sorted=[...Array(hits).fill("A ok"),"B timed-out",mark];
  assert.deepEqual(delivered.slice().sort(),sorted,path);
  assert.ok(delivered.indexOf("B timed-out")<delivered.indexOf(mark),path);
  if (short || schedule==="beforeStore") assert.equal(mark,before,path);
  if (!short) {
    if (schedule==="afterStore") assert.equal(mark,after,path);
    if (mark===before) assert.equal(failure?.message,wrongMark,path);
    else assert.equal(failure,undefined,path);
    const reports=new Script("reports").runInContext(ctx,limits);
    assert.ok(Array.isArray(reports),path);
    assert.deepEqual([...reports],sorted,path);
  }
  assert.equal(ctx.i,3,path);
  const view=new Script(name).runInContext(ctx,limits);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.byteLength,bytes,path);
  assert.equal(view.buffer.byteLength,bytes,path);
  assert.deepEqual([...view],[zero,zero,four,short?zero:one],path);
  if (log) verify(path,plan,view,reads,hits,mark,log,failure);
  return record=>{
    assert.equal(record.buffer,view.buffer,path);
    assert.equal(record.slept[0],100,path);
    assert.equal(record.slept.length-1+misses,record.misses,path);
    assert.ok(record.slept.slice(1).every(n=>n===1),path);
    assert.deepEqual(record.entered,ids.map(id=>({id,mode:schedule})),path);
    assert.deepEqual(record.parked,ids.map(id=>({id,phase:"callback"})),path);
    assert.deepEqual(record.reported,delivered,path);
    assert.equal(record.producers.length,delivered.length,path);
    assert.deepEqual(record.unread,[],path);
    const ended=record.finished.slice().sort();
    assert.ok(ended.includes(3),path);
    assert.equal(ended.length,hits+1,path);
    const old=[];
    for (const id of ended) {
      const worker=record.completed[id];
      assert.equal(worker.left,true,path);
      const own=delivered.filter((_text,i)=>record.producers[i]===id);
      assert.deepEqual(worker.reports,own,path);
      assert.deepEqual(own,id===3?["B timed-out",mark]:["A ok"],path);
      if (log) {
        assert.ok(!old.includes(worker.previous),path);
        old.push(worker.previous);
        if (id===3) assert.equal(worker.load,mark===after?one:zero,path);
      }
    }
    assert.deepEqual(record.stopped,ids.filter(i=>!ended.includes(i)),path);
    assert.deepEqual(record.exitCodes,ids.map(i=>ended.includes(i)?0:1),path);
    const gates=schedule==="late"?[0,1,2]:schedule==="afterStore"?[3]:[];
    assert.deepEqual(record.releases,gates,path);
  };
}

export function observeAtomicWatch2023(cases,harness) {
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
      for (const schedule of ["plain","observed","late","beforeStore","afterStore"]) {
        try {
          await withBlockingAgents(test.row.path,schedule,4,workerURL,identifyChild,
              host=>execute(test,harness,mode,schedule,host),"fifo");
        } catch (cause) {
          throw new Error(test.row.path+" "+mode+" "+schedule,{cause});
        }
      }
      count++;
    }
  }
  process.stdout.write(JSON.stringify(count)+"\n");
}
