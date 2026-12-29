import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { withBlockingAgents } from "./atomic-blocking-channel.mjs";
import { authenticate, identifyChild, expected } from "./atomic-window-meta.mjs";
export { validateAtomicWindow2023 } from "./atomic-window-meta.mjs";

const entry=fileURLToPath(import.meta.url);
const workerURL=new URL("./atomic-window-worker.mjs",import.meta.url);
const limits={timeout:5000};
const install=new Script(`host => {
  const agent={};
  for (const method of ["start","sleep","getReport"]) {
    agent[method]=(...args)=>host[method](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-window-install.js"});

const observes=new Script(`(()=>{
  const log=[],agent=$262.agent;
  const apply=Reflect.apply;
  agent.getReport=new Proxy(agent.getReport,{
    apply(fn,self,args) {
      if (self!==agent || args.length!==0) throw new Error("report call");
      const result=apply(fn,self,args);
      log.push(["read",result]);
      return result;
    }
  });
  assert.sameValue=new Proxy(assert.sameValue,{
    apply(fn,self,args) {
      if (self!==assert || args.length!==3 || typeof args[2]!=="string") {
        throw new Error("sameValue call");
      }
      const answer=apply(fn,self,args);
      log.push(["checked",args[0],args[1],answer]);
      return answer;
    }
  });
  return log;
})()`,{filename:"atomic-window-observe.js"});

function execute(test,harness,mode,schedule,host) {
  const {row,source}=test;
  const {path}=row;
  authenticate(test,harness);
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  // The channel library uses a private start gate even for a worker that
  // creates its own buffer. No broadcast or buffer is exposed to the source.
  const ticket=new SharedArrayBuffer(0);
  install.runInContext(ctx,limits)({
    start(code) {
      assert.equal(arguments.length,1,path);
      host.start(code);
      host.broadcast(ticket);
    },
    getReport:host.getReport,
    sleep:host.sleep
  });
  for (const file of row.harness) {
    new Script(harness.get(file),{filename:file}).runInContext(ctx,limits);
  }
  const seen=schedule==="observed";
  const log=seen?observes.runInContext(ctx,limits):null;
  const body=(mode==="strict"?'"use strict";\n':"")+source;
  assert.equal(new Script(body,{filename:path}).runInContext(ctx,limits),undefined,path);
  assert.equal(ctx.r,"done",path);
  if (seen) {
    const events=expected.flatMap(text=>text==="done" ? [["read",text]] :
      [["read",text],["checked",text,text,undefined]]);
    assert.deepEqual(Array.from(log,row=>[...row]),events,path);
  }
  return record=>{
    assert.equal(record.buffer,ticket,path);
    assert.deepEqual(record.reported,expected,path);
    assert.deepEqual(record.producers,Array(expected.length).fill(0),path);
    assert.equal(record.slept.length,record.misses,path);
    assert.ok(record.slept.every(n=>n===1),path);
    assert.deepEqual(record.entered,[{id:0,mode:schedule}],path);
    assert.deepEqual(record.completed,[{reports:expected.length,left:true}],path);
    assert.deepEqual(record.finished,[0],path);
    assert.deepEqual(record.exitCodes,[0],path);
    assert.deepEqual(record.stopped,[],path);
    assert.deepEqual(record.releases,[],path);
    assert.deepEqual(record.unread,[],path);
  };
}

export function observeAtomicWindow2023(cases,harness) {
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
    authenticate(test,harness);
    for (const mode of test.row.modes) {
      for (const schedule of ["plain","observed"]) {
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
