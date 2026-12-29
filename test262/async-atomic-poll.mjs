import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { isMainThread } from "node:worker_threads";
import { performance } from "node:perf_hooks";
import { setTimeout as delay } from "node:timers/promises";
import { createContext, Script } from "node:vm";
import assert from "node:assert/strict";
import { helpers } from "./async-atomic-agent-meta.mjs";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/waitAsync/bigint/true-for-timeout.js",{"sha256":"38933fe31babb3f8d5c890873acf3080c7fcc3fa6f224bab0a56a0f5ce295e22","kind":"triple64","profile":"asyncAtomicPoll","probes":4}],
  ["test/built-ins/Atomics/waitAsync/returns-result-object-value-is-promise-resolves-to-timed-out.js",{"sha256":"f02b47ea9e4e2f72c3a0bcc1e1d16c1b4fa1a437e40aba3ce6e4715935f1e319","kind":"single32","profile":"asyncAtomicPoll","probes":1}],
  ["test/built-ins/Atomics/waitAsync/true-for-timeout.js",{"sha256":"0362521706f97b271852136aac0c8dbe96519bc3a014ce1c49edace028d79443","kind":"triple32","profile":"asyncAtomicPoll","probes":4}],
]);

export const asyncAtomicPollFor = path => cases.get(path)?.profile;

export function validateAsyncAtomicPoll(row,profile) {
  const {path}=row, spec=cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual(row.features,path.endsWith("/true-for-timeout.js")
    ? ["Atomics.waitAsync","SharedArrayBuffer","TypedArray","Atomics",
        ...(path.includes("/bigint/") ? ["BigInt"] : []),
        "computed-property-names","Symbol","Symbol.toPrimitive","arrow-function"]
    : ["Atomics.waitAsync","TypedArray","SharedArrayBuffer","destructuring-binding","Atomics","arrow-function"],path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,["async"],["sloppy","strict"],["atomicsHelper.js"],[...helpers.keys()]],path);
  return spec;
}

export function authenticate({row,profile,source},harness) {
  const spec=validateAsyncAtomicPoll(row,profile);
  assert.equal(typeof source,"string",row.path);
  assert.equal(sha256(source),spec.sha256,row.path);
  for (const [name,digest] of helpers) {
    const body=harness.get(name);
    assert.equal(typeof body,"string",name);
    assert.equal(sha256(body),digest,name);
  }
  return spec;
}


const entry=fileURLToPath(import.meta.url);
const limits={timeout:1500};

const install=new Script(`host => {
  "use strict";
  const agent={
    getReport(){throw new Error("unexpected getReport");},
    monotonicNow(...args){return host.stamp(...args);}
  };
  globalThis.$262={agent};
  globalThis.setTimeout=(...args)=>host.schedule(...args);
  globalThis.print=(...args)=>host.print(...args);
}`,{filename:"poll-install.js"});

const monitor=new Script(`(capture,instrument) => {
  "use strict";
  const done=$DONE;
  $DONE=function(...args){
    capture.done(...args);
    return Reflect.apply(done,this,args);
  };
  assert.sameValue=new Proxy(assert.sameValue,{
    apply(fn,self,args){
      capture.check(...args);
      return Reflect.apply(fn,self,args);
    }
  });
  const log={ops:Atomics,T:Promise.prototype,A:Array.prototype,O:Object.prototype,
    I:Int32Array.prototype,B:BigInt64Array.prototype,S:SharedArrayBuffer.prototype,
    done:$DONE,calls:[],conversions:[],handlers:[],runs:[],steps:[]};
  if (!instrument) return log;
  Atomics.waitAsync=new Proxy(Atomics.waitAsync,{
    apply(fn,self,args) {
      const i=log.calls.length;
      if (i===1 || i===2) {
        const arg=args[3], key=i===1?"valueOf":Symbol.toPrimitive;
        const before=Object.getOwnPropertyDescriptor(arg,key);
        const proxy=new Proxy(before.value,{
          apply(method,receiver,actual) {
            const result=Reflect.apply(method,receiver,actual);
            log.steps.push("convert"+i);
            log.conversions.push({i,key,receiver,actual,result,before});
            return result;
          }
        });
        Object.defineProperty(arg,key,{...before,value:proxy});
      }
      const result=Reflect.apply(fn,self,args);
      log.calls.push({self,args,result});
      log.steps.push("wait"+i);
      return result;
    }
  });
  Promise.all=new Proxy(Promise.all,{
    apply(fn,self,args) {
      const result=Reflect.apply(fn,self,args);
      if (log.all || self!==Promise) throw new Error("invalid aggregate");
      log.all={args,result};
      return result;
    }
  });
  Promise.prototype.then=new Proxy(Promise.prototype.then,{
    apply(fn,self,args) {
      const index=log.handlers.length;
      const r={self,original:[...args]};
      log.handlers.push(r);
      log.steps.push("subscribe"+index);
      for(let branch=0;branch<args.length;branch++){
        args[branch]=new Proxy(args[branch],{
          apply(callback,receiver,input) {
            const event={index,receiver,branch,input};
            log.runs.push(event);
            event.result=Reflect.apply(callback,receiver,input);
            log.steps.push("reaction"+index);
            return event.result;
          }
        });
      }
      r.result=Reflect.apply(fn,self,args);
      return r.result;
    }
  });
  return log;
}`,{filename:"poll-observer.js"});


function verifyJobs(log,identifiers,path,big,group,output,initialTimeout) {
  const {view,outcomes,valueOf,toPrimitive}=identifiers;
  const n=group?3:1;
  assert.equal(log.calls.length,n,path);
  const expected=["clock0","clock1",...(initialTimeout?[]:["timer0"])];
  if (group) expected.push("wait0","convert1","wait1","convert2","wait2");
  else expected.unshift("wait0");
  const terminal=group?3:0;
  for(let i=0;i<=terminal;i++) expected.push("subscribe"+i);
  assert.deepEqual([...log.steps].slice(0,expected.length),expected,path);

  const inputs=[];
  for(let i=0;i<n;i++) {
    const {self,args,result}=log.calls[i];
    assert.equal(self,log.ops,path);
    assert.equal(args.length,4,path);
    assert.equal(args[0],view,path);
    assert.equal(args[1],0,path);
    assert.equal(args[2],big?0n:0,path);
    assert.equal(args[3],group?[true,valueOf,toPrimitive][i]:1,path);
    assert.equal(Object.getPrototypeOf(result),log.O,path);
    assert.deepEqual(Reflect.ownKeys(result),["async","value"],path);
    assert.equal(result.async,true,path);
    assert.equal(Object.getPrototypeOf(result.value),log.T,path);
    for (const key of ["async","value"]) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(result,key),
        {value:result[key],writable:true,enumerable:true,configurable:true},path);
    }
    inputs.push(result.value);
  }
  assert.equal(new Set(inputs).size,n,path);
  assert.equal(log.conversions.length,group?2:0,path);
  if (group) {
    for(let i=1;i<3;i++) {
      const c=log.conversions[i-1];
      const obj=i===1?valueOf:toPrimitive;
      assert.equal(c.i,i,path);
      assert.equal(c.receiver,obj,path);
      assert.equal(c.key,i===1?"valueOf":Symbol.toPrimitive,path);
      assert.deepEqual(Reflect.ownKeys(obj),[c.key],path);
      assert.deepEqual([...c.actual],i===1?[]:["number"],path);
      assert.equal(c.result,true,path);
      assert.equal(typeof c.before.value,"function",path);
      assert.ok(c.before.writable && c.before.enumerable && c.before.configurable,path);
    }
    assert.equal(log.all.args.length,1,path);
    const array=log.all.args[0];
    assert.equal(Object.getPrototypeOf(array),log.A,path);
    assert.notEqual(array,outcomes,path);
    assert.equal(array.length,3,path);
    for (let i=0;i<3;i++) assert.equal(array[i],inputs[i],path);
  } else {
    assert.equal(log.all,undefined,path);
    assert.equal(identifiers.pending,true,path);
    assert.equal(identifiers.value,inputs[0],path);
  }

  assert.equal(log.handlers.length,terminal+1,path);
  assert.equal(log.runs.length,terminal+1,path);
  const subscriptions=[];
  for (let i=0;i<=terminal;i++) {
    const h=log.handlers[i];
    assert.equal(h.original.length,2,path);
    assert.equal(typeof h.original[0],"function",path);
    assert.equal(typeof h.original[1],"function",path);
    assert.equal(Object.getPrototypeOf(h.result),log.T,path);
    subscriptions.push(h.result);
    if (i<terminal) {
      assert.equal(h.self,inputs[i],path);
      assert.equal(h.original[1],log.handlers[0].original[1],path);
    } else {
      assert.equal(h.self,group?log.all.result:inputs[0],path);
      assert.equal(h.original[1],log.done,path);
      assert.equal(h.result,output,path);
    }
  }
  if (group) {
    assert.equal(new Set([...log.handlers].slice(0,3).map(h=>h.original[0])).size,3,path);
    assert.equal(Object.getPrototypeOf(log.all.result),log.T,path);
    subscriptions.push(log.all.result);
  }
  assert.equal(new Set([...inputs,...subscriptions]).size,n+subscriptions.length,path);
  const order=[];
  for(const r of log.runs) {
    assert.equal(r.receiver,undefined,path);
    assert.equal(r.branch,0,path);
    assert.equal(r.input.length,1,path);
    if (r.index===terminal) {
      assert.equal(order.length,terminal,path);
      assert.equal(r.input[0],outcomes,path);
      assert.equal(r.result,outcomes,path);
    } else {
      order.push(r.index);
      assert.equal(r.input[0],"timed-out",path);
      assert.equal(r.result,undefined,path);
    }
  }
  assert.deepEqual(order.sort(),group?[0,1,2]:[],path);
}


const checkpoint=new Script("");
const inspectOne=new Script("({view:i32a,pending:async,value,outcomes:outcome,wait,lifespan,start})");
const inspectGroup=new Script("({view:typeof i64a==='undefined'?i32a:i64a,outcomes,valueOf,toPrimitive,lifespan,start})");
const consult=new Script(`(group=>{
  const ready=group ? Boolean(outcomes.length) : outcome==="timed-out";
  (0,__atomicTimer)();
  return ready;
})(__group)`);
const pauseLimit=9000;

async function observe(test,harness,strict,mode) {
  const {path}=test.row, spec=authenticate(test,harness);
  const big=spec.kind==="triple64", group=spec.kind!=="single32";
  const realm=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  const calls=[],printed=[],pending=[],checks=[],stamps=[],samples=[];
  const observed=mode!=="plain";
  const began=performance.now();
  const inspect=group?inspectGroup:inspectOne;
  let log,initialTimer,scheduled=0;

  function watchdog() {
    if (performance.now()-began>pauseLimit) throw new Error(path+" timed out at host boundary");
  }
  function stamp() {
    assert.equal(arguments.length,0,path);
    assert.equal(calls.length,0,path);
    log.steps.push("clock"+stamps.length);
    const current=performance.now();
    stamps.push(current);
    return current;
  }
  function schedule(fn,ms) {
    assert.equal(arguments.length,2,path);
    assert.equal(ms,0,path);
    assert.equal(calls.length,0,path);
    assert.equal(pending.length,0,path);
    assert.equal(typeof fn,"function",path);
    assert.equal(fn.name,"wait",path);
    assert.equal(fn.length,0,path);
    initialTimer??=fn;
    assert.equal(fn,initialTimer,path);
    pending.push(fn);
    log.steps.push("timer"+scheduled++);
  }
  function print(text) {
    assert.equal(arguments.length,1,path);
    printed.push(text);
  }
  install.runInContext(realm,limits)({stamp,schedule,print});
  for(const name of helpers.keys()) {
    new Script(harness.get(name),{filename:name}).runInContext(realm,limits);
  }
  log=monitor.runInContext(realm,limits)({
    done(...args){calls.push(args);},
    check(...args){checks.push(args);}
  },observed);

  // Sample the actual binding immediately before invoking the original
  // timer function in the same VM turn. Clock values are never replaced.
  function classified(ready) {
    assert.equal(stamps.length,samples.length+2,path);
    const now=stamps.at(-1);
    assert.ok(Number.isFinite(now) && now>=stamps.at(-2),path);
    const late=now-stamps[0]>1000;
    const decision=late?"deadline":ready?"complete":"later";
    samples.push({ready,late,decision});
    assert.equal(calls.length,decision==="later"?0:1,path);
    assert.equal(pending.length,decision==="later"?1:0,path);
    assert.equal(scheduled,samples.length-calls.length,path);
  }

  const source=(strict==="strict"?'"use strict";\n':"")+test.source;
  const output=new Script(source,{filename:path}).runInContext(realm,limits);
  assert.equal(Object.getPrototypeOf(output),log.T,path);
  assert.ok(Number.isFinite(stamps[0]) && stamps[0]>=0,path);
  classified(false);
  if (mode==="interrupt" && pending.length) await delay(1020);
  while (!calls.length) {
    watchdog();
    await delay(1);
    checkpoint.runInContext(realm,limits);
    const fn=pending.shift();
    Object.defineProperties(realm,{
      __atomicTimer:{value:fn,configurable:true},__group:{value:group,configurable:true}
    });
    try { classified(consult.runInContext(realm,limits)); }
    finally { delete realm.__atomicTimer; delete realm.__group; }
  }

  // An initial or intervening deadline stops polling. The remaining
  // timeout and reaction jobs must still have their normal effects.
  let ids=inspect.runInContext(realm,limits);
  while (group ? !ids.outcomes.length : ids.outcomes===null) {
    watchdog();
    await delay(1);
    checkpoint.runInContext(realm,limits);
    ids=inspect.runInContext(realm,limits);
  }
  await delay(1);
  checkpoint.runInContext(realm,limits);
  assert.equal(ids.start,stamps[0],path);
  assert.equal(ids.lifespan,1000,path);
  assert.equal(pending.length,0,path);
  assert.equal(stamps.length,samples.length+1,path);
  assert.equal(calls.length,1,path);
  const deadline=samples.at(-1).late;
  assert.deepEqual(calls,deadline?[["Test timed out"]]:[[]],path);
  assert.deepEqual(printed,deadline?
    ["Test262:AsyncTestFailure:Test262Error: Test timed out"]:["Test262:AsyncTestComplete"],path);
  const expected=[["function","function",'The value of `typeof Atomics.waitAsync` is "function"']];
  if (group) {
    assert.equal(Object.getPrototypeOf(ids.outcomes),log.A,path);
    assert.deepEqual([...ids.outcomes],Array(3).fill("timed-out"),path);
    if (!deadline) for (let i=0;i<3;i++) {
      expected.push(["timed-out","timed-out",'The value of outcomes['+i+'] is "timed-out"']);
    }
  } else {
    if (initialTimer) assert.equal(initialTimer,ids.wait,path);
    assert.equal(ids.outcomes,"timed-out",path);
  }
  assert.deepEqual(checks,expected,path);
  assert.equal(checks.length,deadline?1:spec.probes,path);
  const {view}=ids;
  assert.equal(Object.getPrototypeOf(view),big?log.B:log.I,path);
  assert.equal(Object.getPrototypeOf(view.buffer),log.S,path);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.buffer.byteLength,group&&!big?16:32,path);
  assert.deepEqual([...view],Array(group?4:8).fill(big?0n:0),path);
  if (observed) verifyJobs(log,ids,path,big,group,output,samples[0].late);
}

export function observeAsyncAtomicPoll(cases,harness) {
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
      for (const schedule of ["plain","observed","interrupt"]) {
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
