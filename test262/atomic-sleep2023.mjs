import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { withBlockingAgents } from "./atomic-blocking-channel.mjs";
import { authenticate, identifyChild, planFor } from "./atomic-sleep-meta.mjs";
export { validateAtomicSleep2023 } from "./atomic-sleep-meta.mjs";

const entry=fileURLToPath(import.meta.url);
const workerURL=new URL("./atomic-sleep-worker.mjs",import.meta.url);
import { limits, requireBlocking } from "./atomic-suspend-probe.mjs";
import { inspect, verify, timeText, statusFailure } from "./atomic-sleep-probe.mjs";
const install=new Script(`host => {
  const agent={};
  for (const method of ["start","broadcast","sleep","getReport"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-sleep-install.js"});

function execute(test,harness,mode,schedule,host) {
  const {row,source}=test;
  const {path}=row;
  const plan=planFor(authenticate(test,harness));
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  requireBlocking(ctx,path);
  const reads=[];
  install.runInContext(ctx,limits)({
    start:host.start,broadcast:host.broadcast,sleep:host.sleep,
    getReport() {
      assert.equal(arguments.length,0,path);
      const text=host.getReport();
      if (text!==null) reads.push(text);
      return text;
    }
  });
  for (const file of row.harness) {
    new Script(harness.get(file),{filename:file}).runInContext(ctx,limits);
  }
  const errorPrototype=ctx.Test262Error.prototype;
  const early=schedule==="early";
  const log=schedule==="plain"?null:inspect(ctx,plan,early?()=>host.release(0):null);
  const body=(mode==="strict"?'"use strict";\n':"")+source;
  let failure;
  try {
    const completion=new Script(body,{filename:path}).runInContext(ctx,limits);
    assert.equal(completion,undefined,path);
  } catch (error) {
    if (Object.getPrototypeOf(error)!==errorPrototype ||
        ![timeText,statusFailure].includes(error.message)) throw error;
    failure=error;
  }
  assert.ok(reads.length===1 || reads.length===2,path);
  assert.equal(new Script("lapse").runInContext(ctx,limits),reads[0],path);
  const duration=Number(reads[0]);
  assert.ok(Number.isFinite(duration) && duration>=0,path);
  const clockOK=duration>=200;
  assert.equal(reads.length,clockOK?2:1,path);

  // When assertion zero failed, preserve the source read history and
  // inspect the unconsumed status only after the original Script stopped.
  let status=reads[1],extraMisses=0;
  const dummy=new Int32Array(new SharedArrayBuffer(4));
  if (!clockOK) {
    assert.equal(failure?.message,timeText,path);
    while ((status=host.getReport())===null) {
      Atomics.wait(dummy,0,0,1);
      extraMisses++;
    }
  }
  assert.ok(status==="timed-out" || status==="not-equal",path);
  if (plan.value===plan.zero) assert.equal(status,"timed-out",path);
  else if (early) assert.equal(status,"not-equal",path);
  if (clockOK && status==="not-equal") assert.equal(failure?.message,statusFailure,path);
  if (clockOK && status==="timed-out") assert.equal(failure,undefined,path);

  const view=new Script(plan.name).runInContext(ctx,limits);
  const {value,one,zero}=plan;
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.byteLength,plan.bytes,path);
  assert.equal(view.buffer.byteLength,plan.bytes,path);
  assert.deepEqual([...view],[value,one,zero,zero],path);
  if (log) verify(path,plan,view,reads,clockOK,status,log,failure);
  return record=>{
    assert.equal(record.buffer,view.buffer,path);
    assert.equal(record.slept[0],100,path);
    assert.equal(record.slept.length-1+extraMisses,record.misses,path);
    assert.ok(record.slept.slice(1).every(n=>n===1),path);
    assert.deepEqual(record.entered,[{id:0,mode:schedule}],path);
    assert.deepEqual(record.reported,[reads[0],status],path);
    assert.deepEqual(record.producers,[0,0],path);
    assert.equal(record.completed.length,1,path);
    const {left,clocks,messages}=record.completed[0];
    assert.equal(left,true,path);
    assert.deepEqual(messages,record.reported,path);
    assert.equal(clocks.length,2,path);
    const [before,after]=clocks;
    assert.ok(clocks.every(Number.isFinite) && before>=0 && after>=before,path);
    assert.equal(after-before,duration,path);
    assert.equal(String(after-before),reads[0],path);
    assert.deepEqual(record.finished,[0],path);
    assert.deepEqual(record.exitCodes,[0],path);
    assert.deepEqual(record.stopped,[],path);
    assert.deepEqual(record.releases,early?[0]:[],path);
    assert.deepEqual(record.unread,[],path);
  };
}

export function observeAtomicSleep2023(cases,harness) {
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
      for (const schedule of ["plain","observed","early"]) {
        try {
          await withBlockingAgents(test.row.path,schedule,1,workerURL,identifyChild,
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
