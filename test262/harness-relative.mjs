import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

import { relativeDate } from "./date-constants.mjs";
const cases = new Map([
  ["test/harness/assertRelativeDateMs.js",{"sha256":"c1a3f5626a22cb9e1e7b6348937ea30c88738765d172560f276cf644326a76f0","kind":"relative","probes":14,"profile":"harnessRelative","passes":9,"catches":5}],
]);

export function requireRelativeHelpers(harness) {
  requireAssertionHelpers(harness);
  relativeDate(harness);
  assert.equal(Intl.DateTimeFormat("en").resolvedOptions().timeZone,"UTC","relative date requires UTC");
}
function prepare(ctx,{path}) {
  assert.equal("thrown" in ctx,false,path);
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(Object.getPrototypeOf(ctx.thrown),ctx.Test262Error.prototype,path);
    assert.equal(ctx.thrown.constructor,ctx.Test262Error,path);
    assert.equal("err" in ctx,false,path);
  };
}
export const harnessRelative=makeObserver(cases,prepare);
const dates=[
  [[1970,0],0],[[1970,0,1,0,0,0,0],0],[[1970,0,1,0,0,0,1],1],[[1970,0,1,0,0,0,-1],-1],
  [[1970,0,1,0,0,1,0],1000],[[1970,0,1,0,0,-1,0],-1000],
  [[1970,0,1,0,2,0,0],120000],[[1970,0,1,0,-2,0,0],-120000],
  [[2016,3,12,13,21,23,24],1460467283024],
  [[1],0],[[-1],0],[[1970,0],1],[[1970,0],-1],[["invalid"],NaN]
];

function intercept(target,name,apply) {
  const descriptor = Object.getOwnPropertyDescriptor(target,name);
  assert.equal(descriptor.writable,true,name);
  Object.defineProperty(target,name,{...descriptor,value:new Proxy(descriptor.value,{apply})});
  return () => Object.defineProperty(target,name,descriptor);
}

export function traceHarnessRelative(ctx,script,path) {
  const spec=cases.get(path);
  const finish=prepare(ctx,{path});
  const restore=[],objects=new Set(),errors=new Set();
  let active,count=0,last;
  try {
    const proto = ctx.Date.prototype;
    const valueOf = proto.valueOf;
    restore.push(intercept(ctx,"assertRelativeDateMs",(fn,self,args)=>{
      const [input,wanted] = dates[count];
      const [date,expected]=args;
      assert.equal(args.length,2,path);
      assert.equal(expected,wanted,path);
      assert.equal(Object.getPrototypeOf(date),proto,path);
      assert.equal(objects.has(date),false,path);
      objects.add(date);
      const normal=count<spec.passes;
      const actual=Reflect.apply(valueOf,date,[]);
      if (normal) assert.equal(actual,wanted,path);
      else {
        assert.equal(ctx.thrown,null,path);
        if (typeof input[0]==="number")
          assert.equal(actual,input.length===1 ? input[0] : 0,path);
        assert.ok(actual!==wanted,path);
      }
      active={date,trace:[]};
      let fault,ret;
      try { ret=Reflect.apply(fn,self,args); } catch(e) { fault=e; }
      const {trace}=active;
      active=undefined;
      assert.equal(trace.length,normal?2:3,path);
      assert.deepEqual(trace[0],["valueOf",actual],path);
      assert.equal(trace[1][0],"getTimezoneOffset",path);
      const offset=trace[1][1];
      if(Number.isNaN(actual)) assert.ok(Number.isNaN(offset),path);
      else assert.ok(offset===0,path);
      assert.equal(actual-offset*60000===expected,normal,path);
      count++;
      if(normal) {
        assert.equal(fault,undefined,path);
        assert.equal(ret,undefined,path);
        return ret;
      }
      assert.equal(Object.getPrototypeOf(fault),ctx.Test262Error.prototype,path);
      assert.equal(trace[2][0],"toString",path);
      assert.equal(typeof trace[2][1],"string",path);
      assert.equal(fault.message,"Expected "+trace[2][1]+" to be "+expected+
        " milliseconds from the Unix epoch",path);
      assert.equal(errors.has(fault),false,path);
      errors.add(fault);
      last=fault;
      throw fault;
    }));
    for(const name of ["valueOf","getTimezoneOffset","toString"]) {
      restore.push(intercept(proto,name,(fn,receiver,args)=>{
        assert.equal(receiver,active.date,path);
        assert.equal(args.length,0,path);
        const result=Reflect.apply(fn,receiver,args);
        active.trace.push([name,result]);
        return result;
      }));
    }
    finish(script.runInContext(ctx,{timeout:1000}));
    assert.equal(count,spec.probes,path);
    assert.equal(objects.size,spec.probes,path);
    assert.equal(errors.size,spec.catches,path);
    assert.equal(ctx.thrown,last,path);
  } finally {
    for (const undo of restore.reverse()) undo();
  }
}
