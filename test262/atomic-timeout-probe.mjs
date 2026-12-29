import assert from "node:assert/strict";
import { Script } from "node:vm";
import { limits } from "./atomic-suspend-probe.mjs";

const probe=new Script(`(agents,release)=>{
  const ops=Atomics, agent=$262.agent, apply=Reflect.apply;
  const log={proto:Int32Array.prototype,sab:SharedArrayBuffer.prototype,
    index:0,reads:[],checks:[],ready:false};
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
      if (self!==ops || !log.capability || args.length!==2 || args[1]!==1 || log.ready) {
        throw Error("readiness order");
      }
      if (!log.view) log.view=args[0];
      if (log.view!==args[0]) throw Error("readiness receiver");
      const seen=apply(fn,self,args);
      if (!Number.isInteger(seen) || seen<log.index || seen>agents) throw Error("readiness counter");
      log.index=seen;
      if (seen===agents) log.ready=true;
      return seen;
    }
  });
  ops.notify=new Proxy(ops.notify,{
    apply(fn,self,args) {
      if (self!==ops || !log.ready || log.notice || log.checks.length!==1) throw Error("notify order");
      const before=[...args[0]];
      const result=apply(fn,self,args);
      log.notice={args,result,before,after:[...args[0]]};
      if (release) release();
      return result;
    }
  });
  agent.getReport=new Proxy(agent.getReport,{
    apply(fn,self,args) {
      if (self!==agent || !log.notice || !log.checks[1]?.passed || args.length ||
          log.reads.length>=agents) throw Error("report order");
      const result=apply(fn,self,args);
      log.reads.push(result);
      return result;
    }
  });
  return log;
}`,{filename:"atomic-timeout-probe.js"});

export function inspect(ctx,plan,release) {
  return probe.runInContext(ctx,limits)(plan.agents,release);
}

export function verify(path,plan,view,reads,hits,log,failure) {
  const {agents,count,caption,arg}=plan;
  const cap=log.capability;
  assert.equal(cap.result,"not-equal",path);
  assert.equal(Object.getPrototypeOf(cap.args[0]),log.proto,path);
  assert.equal(Object.getPrototypeOf(cap.args[0].buffer),log.sab,path);
  assert.notEqual(cap.args[0].buffer,view.buffer,path);
  assert.equal(cap.args[0].byteLength,4,path);
  assert.deepEqual([...cap.args[0]],[0],path);
  assert.deepEqual([...cap.args].slice(1),[0,1],path);
  assert.equal(log.view,view,path);
  assert.equal(Object.getPrototypeOf(view),log.proto,path);
  assert.equal(Object.getPrototypeOf(view.buffer),log.sab,path);
  assert.equal(log.index,agents,path);
  assert.equal(log.notice.args[0],view,path);
  assert.deepEqual([...log.notice.args].slice(1),[0,arg],path);
  assert.deepEqual([...log.notice.before],[0,agents,0,0],path);
  assert.deepEqual([...log.notice.after],[0,agents,0,0],path);
  assert.equal(log.notice.result,hits,path);
  assert.deepEqual([...log.reads],reads,path);
  const expected=[
    [agents,agents,"Reporting number of 'agents' equals the value of 'expected'"],
    [hits,count,caption]
  ];
  if (hits===count) {
    for (let i=0;i<agents;i++) {
      const text=i<count?"ok":"timed-out";
      expected.push([text,text,count?'The value of reports[i] is "'+text+'"':
        '$262.agent.getReport() returns "timed-out"']);
    }
  }
  assert.deepEqual(Array.from(log.checks,entry=>[...entry.args]),expected,path);
  for (let i=0;i<expected.length;i++) {
    const ok=i!==1 || hits===count;
    assert.equal(log.checks[i].passed,ok,path);
    if (!ok) assert.equal(log.checks[i].error,failure,path);
  }
}
