import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { literalProbes } from "./literal-probes.mjs";
import { withAgent } from "./atomic-agent-channel.mjs";
import { authenticate, helpers, identifyChild, planFor } from "./atomic-agent-meta.mjs";

export { atomicAgentFor, validateAtomicAgent } from "./atomic-agent-meta.mjs";
export function atomicAgentProfile(profile) { return profile==="atomicAgent"; }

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

const probe=new Script(`big => {
  const log={ops:Atomics,proto:big ? BigInt64Array.prototype : Int32Array.prototype,
    sab:SharedArrayBuffer.prototype,witnesses:[],notices:[],zeros:0,ready:0};
  const zero=big ? 0n : 0, one=big ? 1n : 1;
  Atomics.load=new Proxy(Atomics.load,{
    apply(fn,self,args) {
      const result=Reflect.apply(fn,self,args);
      if (self!==Atomics || args.length!==2 || args[1]!==1 || log.ready!==0) {
        throw new Error("unexpected readiness poll");
      }
      if (!log.view) log.view=args[0];
      if (args[0]!==log.view) throw new Error("readiness receiver changed");
      if (Object.is(result,zero)) log.zeros++;
      else if (Object.is(result,one)) log.ready++;
      else throw new Error("invalid readiness word");
      return result;
    }
  });
  for (const name of ["wait","notify"]) {
    Atomics[name]=new Proxy(Atomics[name],{
      apply(fn,self,args) {
        const result=Reflect.apply(fn,self,args);
        const list=name==="wait" ? log.witnesses : log.notices;
        list.push({self,args,result,ready:log.ready});
        return result;
      }
    });
  }
  return log;
}`,{filename:"atomic-agent-parent-observation.js"});

function inspectParent(ctx,path,spec,plan) {
  const {one,big,empty,stored,kind,zero,reports}=plan;
  const log=probe.runInContext(ctx,limits)(big);
  const checks=literalProbes(ctx,path);
  return record=>{
    const view=new Script(big ? "i64a" : "i32a").runInContext(ctx,limits);
    assert.equal(log.view,view,path);
    assert.equal(log.ready,1,path);
    assert.equal(Object.getPrototypeOf(view),log.proto,path);
    assert.equal(view.buffer,record.buffer,path);
    assert.equal(Object.getPrototypeOf(view.buffer),log.sab,path);
    assert.equal(view.buffer.byteLength,plan.bytes,path);
    assert.equal(view.byteOffset,0,path);
    assert.deepEqual([...view],empty ? [zero,one] :
      [stored ? plan.saved : zero,one,zero,zero],path);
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
    checks.same(one,"Reporting number of 'agents' equals the value of 'expected'");
    for (const [i,value] of reports.entries()) {
      const label=kind==="store32" && i===0 ? "value.toString()" : '"'+value+'"';
      checks.same(value,"$262.agent.getReport() returns "+label);
    }
    assert.equal(log.notices.length,stored ? 0 : 1,path);
    if (!stored) {
      const note=log.notices[0];
      assert.equal(note.self,log.ops,path);
      assert.equal(note.ready,1,path);
      assert.equal(note.args[0],view,path);
      assert.deepEqual([...note.args].slice(1),empty ? [0,1] : [0],path);
      assert.equal(note.result,0,path);
      checks.same(0,empty ? "Atomics.notify(i32a, 0, 1) returns 0" :
        "Atomics.notify(i32a, 0) returns 0");
    }
    checks.finish(spec.probes+1);
  };
}

async function observe(test,harness,mode,inspect) {
  const {path}=test.row;
  const spec=authenticate(test,harness),plan=planFor(spec.kind);
  await withAgent(path,inspect,workerURL,identifyChild,host=>{
    const ctx=createContext({},{
      microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
    });
    install.runInContext(ctx,limits)(host);
    for (const name of helpers.keys()) {
      new Script(harness.get(name),{filename:name}).runInContext(ctx,limits);
    }
    const verify=inspect ? inspectParent(ctx,path,spec,plan) : null;
    const source=(mode==="strict" ? '"use strict";\n' : "")+test.source;
    const result=new Script(source,{filename:path}).runInContext(ctx,limits);
    assert.equal(result,undefined,path);
    return record=>{
      assert.deepEqual(record.reported,plan.reports,path);
      const emptyPolls=record.polled.filter(x=>x===null).length;
      assert.deepEqual(record.slept,[
        ...(plan.empty ? [] : [100]),...Array(emptyPolls).fill(1)
      ],path);
      verify?.(record);
    };
  });
}

export function observeAtomicAgent(cases,harness) {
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
