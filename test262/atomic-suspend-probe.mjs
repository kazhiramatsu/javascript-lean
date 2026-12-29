import assert from "node:assert/strict";
import { Script } from "node:vm";

export const limits={timeout:5000};
const canSuspend=new Script(`Atomics.wait(new Int32Array(new SharedArrayBuffer(4)),0,0,0)`);
export function requireBlocking(ctx,path) {
  assert.equal(canSuspend.runInContext(ctx,limits),"timed-out",path);
}

const probe=new Script(`(big,worker)=>{
  const ops=Atomics, proto=big?BigInt64Array.prototype:Int32Array.prototype;
  const log={proto,sab:SharedArrayBuffer.prototype,waits:[],steps:[]};
  const own=Object.hasOwn;
  const object=Object.prototype;
  const first=object.valueOf;
  const hint=Symbol.toPrimitive;
  if (worker) ops.add=new Proxy(ops.add,{
    apply(fn,self,args) {
      if (self!==ops || log.add || log.waits.length) throw new Error("bad increment");
      const prior=Reflect.apply(fn,self,args);
      log.add={args,prior};
      log.steps.push("add");
      return prior;
    }
  });
  ops.wait=new Proxy(ops.wait,{
    apply(fn,self,args) {
      if (self!==ops || args.length!==4) throw new Error("bad wait");
      const input=args[3], hooks=[];
      const info={args,hooks};
      log.waits.push(info);
      log.steps.push("begin");
      function watch(method,name) {
        return new Proxy(method,{
          apply(target,receiver,values) {
            if (receiver!==input) throw new Error("bad numeric receiver");
            const result=Reflect.apply(target,receiver,values);
            hooks.push([name,...values,result===input?"receiver":result]);
            return result;
          }
        });
      }
      let back;
      if (input!==null && typeof input==="object") {
        if (Object.getPrototypeOf(input)!==object) throw new Error("unexpected prototype");
        const keys=Reflect.ownKeys(input);
        if (keys.length!==1) throw new Error("bad hook count");
        const key=keys[0];
        const method=input[key];
        if (!own(input,key) || typeof method!=="function") throw new Error("missing own method");
        if (key===hint) info.name="toPrimitive";
        else if (key==="valueOf" || key==="toString") info.name=key;
        else throw new Error("unexpected hook");
        input[key]=watch(method,info.name);
        if (key==="toString") object.valueOf=watch(first,"inherited");
        back=()=>{ input[key]=method; object.valueOf=first; };
      }
      try {
        const result=Reflect.apply(fn,self,args);
        info.result=result;
        log.steps.push("end");
        return result;
      } finally {
        if (back) back();
      }
    }
  });
  return log;
}`,{filename:"atomic-suspend-probe.js"});

export function instrument(ctx,plan) {
  return probe.runInContext(ctx,limits)(plan.big,plan.worker);
}

export function verify(log,plan,path,ctx,view) {
  const {worker,kind,counts,value,zero,one,bytes}=plan;
  assert.equal(view.length,4,path);
  assert.equal(view.byteOffset,0,path);
  assert.equal(view.byteLength,bytes,path);
  assert.equal(Object.getPrototypeOf(view),log.proto,path);
  assert.equal(view.buffer.byteLength,bytes,path);
  assert.deepEqual(Array.from(view),[zero,worker?one:zero,zero,zero],path);
  if (worker) {
    assert.equal(log.add.args[0],view,path);
    assert.deepEqual(Array.from(log.add.args).slice(1),[1,one],path);
    assert.equal(log.add.prior,zero,path);
  } else {
    assert.equal(Object.getPrototypeOf(view.buffer),log.sab,path);
  }
  const sequence=Array.from({length:counts},()=>["begin","end"]).flat();
  if (worker) sequence.unshift("add");
  assert.deepEqual(Array.from(log.steps),sequence,path);
  assert.equal(log.waits.length,counts,path);
  const refs=new Set();
  for (const [i,w] of log.waits.entries()) {
    assert.equal(w.args[0],view,path);
    assert.equal(w.args[1],0,path);
    assert.equal(w.args[2],zero,path);
    assert.equal(w.result,"timed-out",path);
    const hooks=Array.from(w.hooks,row=>[...row]);
    if (i===0 && kind!=="obj") {
      assert.equal(w.args[3],value,path);
      assert.equal(w.name,undefined,path);
      assert.deepEqual(hooks,[],path);
    } else {
      const name=i===2?"toPrimitive":i===1 && kind==="obj"?"toString":"valueOf";
      assert.equal(w.name,name,path);
      assert.equal(w.args[3],new Script(name).runInContext(ctx,limits),path);
      assert.ok(!refs.has(w.args[3]),path);
      refs.add(w.args[3]);
      const wanted=name==="toPrimitive"?[[name,"number",value]]:
        name==="toString"?[["inherited","receiver"],[name,"0"]]:[[name,value]];
      assert.deepEqual(hooks,wanted,path);
    }
  }
}
