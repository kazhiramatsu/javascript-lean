import assert from "node:assert/strict";
import { Script } from "node:vm";
import { limits } from "./atomic-suspend-probe.mjs";

const probe=new Script(`(big,released,beforeStore,afterStore)=>{
  const ops=Atomics, agent=$262.agent, apply=Reflect.apply;
  const done=big?4n:4, zero=big?0n:0;
  const log={proto:big?BigInt64Array.prototype:Int32Array.prototype,sab:SharedArrayBuffer.prototype,
    index:zero,reads:[],checks:[],ready:false};
  assert.sameValue=new Proxy(assert.sameValue,{
    apply(fn,self,args) {
      const item={args};
      log.checks.push(item);
      try {
        const result=apply(fn,self,args);
        item.passed=true;
        return result;
      } catch (err) {
        item.passed=false;
        item.error=err;
        throw err;
      }
    }
  });
  ops.wait=new Proxy(ops.wait,{
    apply(fn,self,args) {
      if (self!==ops || log.capability) throw Error("safeBroadcast probe");
      const result=apply(fn,self,args);
      log.capability={args,result};
      return result;
    }
  });
  ops.load=new Proxy(ops.load,{
    apply(fn,self,args) {
      if (self!==ops || !log.capability || args.length!==2 || args[1]!==2 || log.ready) {
        throw Error("readiness order");
      }
      if (!log.view) log.view=args[0];
      if (log.view!==args[0]) throw Error("readiness receiver");
      const seen=apply(fn,self,args);
      if (typeof seen!==typeof done || seen<log.index || seen>done) throw Error("readiness counter");
      log.index=seen;
      if (seen===done) log.ready=true;
      return seen;
    }
  });
  ops.notify=new Proxy(ops.notify,{
    apply(fn,self,args) {
      if (self!==ops || !log.ready || log.notice || log.checks.length!==1) throw Error("notify order");
      const before=[...args[0]];
      const result=apply(fn,self,args);
      log.notice={args,result,before,after:[...args[0]]};
      released(result);
      return result;
    }
  });
  ops.store=new Proxy(ops.store,{
    apply(fn,self,args) {
      if (self!==ops || log.notice?.result!==3 || log.store || !log.checks[1]?.passed) {
        throw Error("marker order");
      }
      beforeStore();
      const before=[...args[0]];
      const result=apply(fn,self,args);
      log.store={args,result,before,after:[...args[0]]};
      afterStore();
      return result;
    }
  });
  agent.getReport=new Proxy(agent.getReport,{
    apply(fn,self,args) {
      if (self!==agent || !log.store || args.length || log.reads.length>=5) {
        throw Error("report order");
      }
      const result=apply(fn,self,args);
      log.reads.push(result);
      return result;
    }
  });
  return log;
}`,{filename:"atomic-watch-probe.js"});

export function inspect(ctx,plan,released,beforeStore,afterStore) {
  return probe.runInContext(ctx,limits)(plan.big,released,beforeStore,afterStore);
}

export const after="W timeout after Atomics.notify";
export const before="W timeout before Atomics.notify";
const last='The value of reports[NUMAGENT + 1] is "'+after+'"';
export const wrongMark=last+' Expected SameValue(«"'+before+'"», «"'+after+'"») to be true';

export function verify(path,plan,view,reads,hits,mark,log,failure) {
  const {big,zero,one,four,caption}=plan;
  const cap=log.capability;
  assert.equal(cap.result,"not-equal",path);
  assert.equal(Object.getPrototypeOf(cap.args[0]),log.proto,path);
  assert.equal(Object.getPrototypeOf(cap.args[0].buffer),log.sab,path);
  assert.notEqual(cap.args[0].buffer,view.buffer,path);
  assert.equal(cap.args[0].byteLength,big?8:4,path);
  assert.deepEqual([...cap.args[0]],[zero],path);
  assert.deepEqual([...cap.args].slice(1),[0,one],path);
  assert.equal(log.view,view,path);
  assert.equal(Object.getPrototypeOf(view),log.proto,path);
  assert.equal(Object.getPrototypeOf(view.buffer),log.sab,path);
  assert.equal(log.index,four,path);
  assert.equal(log.notice.args[0],view,path);
  assert.deepEqual([...log.notice.args].slice(1),[0],path);
  assert.deepEqual([...log.notice.before],[zero,zero,four,zero],path);
  assert.deepEqual([...log.notice.after],[zero,zero,four,zero],path);
  assert.equal(log.notice.result,hits,path);
  assert.equal(!!log.store,hits===3,path);
  assert.deepEqual([...log.reads],reads,path);
  const expected=[
    [four,four,"Reporting number of 'agents' equals the value of 'expected'"],
    [hits,3,caption]
  ];
  if (hits===3) {
    assert.equal(log.store.args[0],view,path);
    assert.deepEqual([...log.store.args].slice(1),[3,one],path);
    assert.deepEqual([...log.store.before],[zero,zero,four,zero],path);
    assert.deepEqual([...log.store.after],[zero,zero,four,one],path);
    assert.equal(log.store.result,one,path);
    for (let i=0;i<3;i++) expected.push(["A ok","A ok",'The value of reports[i] is "A ok"']);
    expected.push(["B timed-out","B timed-out",'The value of reports[NUMAGENT] is "B timed-out"']);
    expected.push([mark,after,last]);
  }
  assert.deepEqual(Array.from(log.checks,entry=>[...entry.args]),expected,path);
  for (let i=0;i<expected.length;i++) {
    const passed=i!==expected.length-1 || (hits===3 && mark===after);
    assert.equal(log.checks[i].passed,passed,path);
    if (!passed) assert.equal(log.checks[i].error,failure,path);
  }
}
