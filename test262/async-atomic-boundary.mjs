import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { completionMonitor } from "./jobs.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { withAgent } from "./async-atomic-boundary-channel.mjs";
import { helpers, authenticate, identifyChild, reports } from "./async-atomic-boundary-meta.mjs";
export { asyncAtomicBoundaryFor, validateAsyncAtomicBoundary } from "./async-atomic-boundary-meta.mjs";

const entry=fileURLToPath(import.meta.url);
const workerURL=new URL("./async-atomic-boundary-worker.mjs",import.meta.url);
const limits={timeout:8000};
const install=new Script(`bridge => {
  globalThis.$262={agent:{
    start(...args) { bridge.start(...args); },
    getReport(...args) { return bridge.getReport(...args); }
  }};
  globalThis.setTimeout=(...args)=>bridge.schedule(...args);
}`,{filename:"boundary-install.js"});

const probe=new Script(`(() => {
  "use strict";
  const agent=$262.agent, use=Reflect.apply, nativeThen=Promise.prototype.then;
  const log={agent,requests:[],registrations:[],steps:[],calls:[],starts:0,
    promise:Promise.prototype,async:Object.getPrototypeOf(async()=>{})};
  agent.start=new Proxy(agent.start,{
    apply(fn,self,args) {
      log.steps.push("start");
      log.starts++;
      log.startReceiver=self;
      return use(fn,self,args);
    }
  });
  asyncTest=new Proxy(asyncTest,{
    apply(fn,self,args) {
      log.steps.push("asyncTest");
      log.callback=args[0];
      args[0]=new Proxy(args[0],{
        apply(inner,that,obs) {
          log.steps.push("enter");
          const result=use(inner,that,obs);
          log.calls.push({that,obs,result});
          return result;
        }
      });
      return use(fn,self,args);
    }
  });
  agent.getReportAsync=new Proxy(agent.getReportAsync,{
    apply(fn,self,args) {
      log.steps.push("read");
      const result=use(fn,self,args);
      log.requests.push({self,args,result});
      use(nativeThen,Promise.resolve(),[()=>{log.steps.push("checkpoint");}]);
      return result;
    }
  });
  Promise.prototype.then=new Proxy(nativeThen,{
    apply(fn,self,args) {
      log.steps.push("then");
      const record={self,args:[...args],called:[]};
      log.registrations.push(record);
      const pair=args.map((arm,k)=>new Proxy(arm,{
        apply(f,that,values) {
          log.steps.push("reaction");
          record.called.push({k,that,values});
          record.returned=use(f,that,values);
          return record.returned;
        }
      }));
      record.out=use(fn,self,pair);
      return record.out;
    }
  });
  $DONE=new Proxy($DONE,{
    apply(fn,self,args) {
      log.steps.push("done");
      return use(fn,self,args);
    }
  });
  return log;
})()`,{filename:"boundary-probe.js"});

function inspectParent(ctx,path) {
  const checks=literalProbes(ctx,path);
  const log=probe.runInContext(ctx,limits);
  return ()=>{
    assert.equal(log.starts,1,path);
    assert.equal(log.startReceiver,log.agent,path);
    assert.equal(Object.getPrototypeOf(log.callback),log.async,path);
    assert.equal(log.calls.length,1,path);
    assert.equal(log.calls[0].obs.length,0,path);
    assert.equal(Object.getPrototypeOf(log.calls[0].result),log.promise,path);
    assert.deepEqual([...log.steps],[
      "start","asyncTest","enter","read","then","checkpoint","read",
      "checkpoint","read","checkpoint","reaction","done"
    ],path);
    assert.equal(log.requests.length,3,path);
    assert.equal(log.registrations.length,1,path);
    const sub=log.registrations[0];
    assert.equal(sub.self,log.calls[0].result,path);
    assert.equal(sub.args.length,2,path);
    for (const arm of sub.args) assert.equal(typeof arm,"function",path);
    assert.equal(sub.called.length,1,path);
    assert.equal(sub.called[0].k,0,path);
    assert.deepEqual([...sub.called[0].values],[undefined],path);
    assert.equal(sub.returned,undefined,path);
    assert.equal(Object.getPrototypeOf(sub.out),log.promise,path);
    const tickets=new Set([sub.out,sub.self]);
    for (const {self,args,result} of log.requests) {
      assert.equal(self,log.agent,path);
      assert.equal(args.length,0,path);
      assert.equal(Object.getPrototypeOf(result),log.promise,path);
      tickets.add(result);
    }
    assert.equal(tickets.size,5,path);
    checks.same("function",'The value of `typeof Atomics.waitAsync` is "function"');
    for (const [i,value] of reports.entries()) {
      checks.same(value,'The value of outcomes['+i+'] is "'+value+'"');
    }
    checks.finish(4);
  };
}

async function observe(test,harness,mode,inspect) {
  const {path}=test.row;
  const spec=authenticate(test,harness);
  await withAgent(path,inspect,workerURL,identifyChild,async host=>{
    const ctx=createContext({},{
      microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
    });
    const timers=[];
    function schedule(fn,delay) {
      assert.equal(arguments.length,2,path);
      assert.equal(typeof fn,"function",path);
      assert.equal(delay,1000,path);
      assert.equal(timers.length,0,path);
      timers.push({fn,delay});
    }
    // The pinned helper explicitly waits for this timer only on a miss.
    // Never infer delivery or test success from a delay.
    async function checkpoint(realm,complete) {
      while (!complete()) {
        host.watchdog("getReportAsync");
        assert.equal(timers.length,1,path);
        const {fn,delay}=timers.shift();
        await new Promise(resolve=>setTimeout(resolve,delay));
        host.watchdog("getReportAsync callback");
        Object.defineProperty(realm,"__boundaryPoll",{value:fn,configurable:true});
        try {
          new Script("(0,__boundaryPoll)()").runInContext(realm,limits);
        } finally {
          delete realm.__boundaryPoll;
        }
      }
      assert.equal(timers.length,0,path);
    }
    install.runInContext(ctx,limits)({...host,schedule});
    for (const name of helpers.keys()) {
      new Script(harness.get(name),{filename:name}).runInContext(ctx,limits);
    }
    const finish=completionMonitor(ctx,path,false,spec.probes,false,true,0,checkpoint);
    const verify=inspect ? inspectParent(ctx,path) : null;
    const source=(mode==="strict" ? '"use strict";\n' : "")+test.source;
    const result=new Script(source,{filename:path}).runInContext(ctx,limits);
    assert.equal(result,undefined,path);
    await finish();
    return record=>{
      assert.deepEqual(record.reported,reports,path);
      assert.deepEqual(record.polled.filter(v=>v!==null),record.reported,path);
      assert.equal(timers.length,0,path);
      verify?.();
    };
  });
}

export function observeAsyncAtomicBoundary(cases,harness) {
  if (!cases.length) return 0;
  const tests=cases.map(({row,profile,source})=>{
    const test={row,profile,source};
    authenticate(test,harness);
    return test;
  });
  const expected=tests.reduce((n,t)=>n+t.row.modes.length,0);
  const scripts=[...helpers.keys()].map(name=>[name,harness.get(name)]);
  const count=execFileSync(process.execPath,["--unhandled-rejections=strict",entry],{
    input:JSON.stringify({tests,scripts}),encoding:"utf8",stdio:"pipe",timeout:120000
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
