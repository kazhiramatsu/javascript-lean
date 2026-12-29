import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { identifyChild, reports } from "./async-atomic-boundary-meta.mjs";

const {path,code,inspect,port}=workerData;
const limits={timeout:1800};
const install=new Script(`bridge => {
  globalThis.$262={agent:{
    report(...args) { bridge.report(...args); },
    leaving(...args) { bridge.leaving(...args); }
  }};
}`,{filename:"boundary-worker-install.js"});

// Record each actual native call and the callable hook it selects.
// The probe never coerces the original index on its own.
const probe=new Script(`big => {
  "use strict";
  const proto=big ? BigInt64Array.prototype : Int32Array.prototype;
  const log={proto,sab:SharedArrayBuffer.prototype,ops:Atomics,object:Object.prototype,
    array:Array.prototype,steps:[],calls:[],pairs:[],joins:[],buffers:[]};
  const use=Reflect.apply;
  globalThis.SharedArrayBuffer=new Proxy(SharedArrayBuffer,{
    construct(fn,args,target) {
      const buffer=Reflect.construct(fn,args,target);
      log.buffers.push({args,buffer});
      return buffer;
    }
  });
  function around(method,fn,self,args) {
    const input=method==="fill"?self:args[0];
    const index=method==="fill"?null:args[1];
    const call={method,self,args,input,before:[...input],hooks:[]};
    log.calls.push(call);
    log.steps.push(method);
    let undo;
    if (index!==null && typeof index==="object") {
      const name=typeof index.valueOf==="function" ? "valueOf" : "toString";
      const desc=Object.getOwnPropertyDescriptor(index,name);
      const value=new Proxy(desc.value,{
        apply(f,receiver,operands) {
          const result=use(f,receiver,operands);
          call.hooks.push({name,receiver,operands,result});
          return result;
        }
      });
      Object.defineProperty(index,name,{...desc,value});
      undo=()=>Object.defineProperty(index,name,desc);
    }
    try { call.result=use(fn,self,args); }
    finally { undo?.(); }
    call.after=[...input];
    if (method==="waitAsync") {
      log.pairs.push(call.result);
      Promise.resolve().then(()=>{ log.steps.push("checkpoint"); });
    }
    return call.result;
  }
  function trace(obj,name) {
    obj[name]=new Proxy(obj[name],{apply(fn,self,args){return around(name,fn,self,args);}});
  }
  trace(proto,"fill");
  trace(Atomics,"store");
  trace(Atomics,"waitAsync");
  Array.prototype.join=new Proxy(Array.prototype.join,{
    apply(fn,self,args) {
      const result=use(fn,self,args);
      log.steps.push("join");
      log.joins.push({self,args,values:[...self],result});
      return result;
    }
  });
  return log;
}`,{filename:"boundary-worker-probe.js"});

function verify(log,big) {
  const size=big ? 2048 : 1024, width=big ? 8 : 4;
  const zero=big ? 0n : 0, saved=big ? 37n : 37;
  const expected=["waitAsync","checkpoint","report","waitAsync","checkpoint","report"];
  for (let j=0;j<5;j++) expected.push("fill","store","waitAsync","checkpoint");
  expected.push("join","report","leaving");
  assert.deepEqual([...log.steps],expected,path);
  assert.equal(log.calls.length,17,path);
  assert.equal(log.buffers.length,1,path);
  const {buffer,args}=log.buffers[0],view=log.calls[0].input;
  assert.deepEqual([...args],[size],path);
  assert.equal(Object.getPrototypeOf(buffer),log.sab,path);
  assert.equal(buffer.byteLength,size,path);
  assert.equal(Object.getPrototypeOf(view),log.proto,path);
  assert.equal(view.buffer,buffer,path);
  assert.equal(view.length,20,path);
  assert.equal(view.byteOffset,32,path);
  assert.equal(view.byteLength,width*20,path);

  const cells=Array(20).fill(zero);
  let object;
  for (const [pos,call] of log.calls.entries()) {
    const {input,self,method,args,hooks,result}=call;
    assert.equal(input,view,path);
    assert.deepEqual([...call.before],cells,path);
    assert.equal(self,method==="fill"?view:log.ops,path);
    if (method==="fill") {
      assert.deepEqual([...args],[zero],path);
      cells.fill(zero);
      assert.equal(result,view,path);
      assert.equal(hooks.length,0,path);
    } else {
      assert.equal(args[0],view,path);
      const g=Math.floor((pos-2)/3);
      const index=args[1];
      if (g<3) {
        const raw=g<0 ? 0 : [-0,"-0",19][g];
        assert.ok(Object.is(index,raw),path);
        assert.equal(hooks.length,0,path);
      } else {
        assert.equal(Object.getPrototypeOf(index),log.object,path);
        if (method==="store") object=index;
        else assert.equal(index,object,path);
        if (g===4) assert.equal(index.valueOf,false,path);
        assert.equal(hooks.length,1,path);
        const hook=hooks[0];
        assert.equal(hook.name,g===3?"valueOf":"toString",path);
        assert.equal(hook.receiver,index,path);
        assert.equal(hook.operands.length,0,path);
        assert.equal(hook.result,g===3?0:"0",path);
      }
      if (method==="store") {
        assert.equal(args.length,3,path);
        assert.equal(args[2],saved,path);
        assert.equal(result,saved,path);
        cells[g===2?19:0]=saved;
      } else {
        assert.equal(method,"waitAsync",path);
        assert.equal(args.length,pos<2?4:3,path);
        assert.equal(args[2],pos===1?saved:zero,path);
        if (pos<2) assert.equal(args[3],0,path);
        assert.equal(Object.getPrototypeOf(result),log.object,path);
        assert.deepEqual(Reflect.ownKeys(result),["async","value"],path);
        for (const key of ["async","value"]) {
          const desc=Object.getOwnPropertyDescriptor(result,key);
          assert.ok(desc.writable && desc.configurable && desc.enumerable,path);
          assert.equal(desc.value,key==="async"?false:pos===0?"timed-out":"not-equal",path);
        }
      }
    }
    assert.deepEqual([...call.after],cells,path);
  }
  assert.equal(new Set(log.pairs).size,7,path);
  assert.equal(log.joins.length,1,path);
  const joined=log.joins[0];
  assert.equal(Object.getPrototypeOf(joined.self),log.array,path);
  assert.deepEqual([...joined.values],Array(5).fill("not-equal"),path);
  assert.deepEqual([...joined.args],[","],path);
  assert.equal("C "+joined.result,reports[2],path);
  assert.deepEqual([...view],cells,path);
  const bytes=new Uint8Array(buffer);
  assert.ok(bytes.subarray(0,32).every(b=>b===0),path);
  assert.ok(bytes.subarray(32+20*width).every(b=>b===0),path);
}

function execute() {
  const {kind}=identifyChild(path,code);
  const big=kind==="big";
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate", codeGeneration:{strings:false,wasm:false}
  });
  let left=false, count=0, log;
  install.runInContext(ctx,limits)({
    report(text) {
      assert.equal(arguments.length,1,path);
      assert.equal(left,false,path);
      assert.ok(count<reports.length,path);
      assert.equal(text,reports[count++],path);
      log?.steps.push("report");
      port.postMessage({op:"report",text});
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.equal(left,false,path);
      assert.equal(count,reports.length,path);
      left=true;
      log?.steps.push("leaving");
    }
  });
  if (inspect) log=probe.runInContext(ctx,limits)(big);
  const proto=new Script("Promise.prototype").runInContext(ctx,limits);
  const tested=new Script(code,{filename:path+"#worker"});
  port.postMessage({op:"ready"});
  const result=tested.runInContext(ctx,limits);
  assert.equal(left,true,path);
  assert.equal(Object.getPrototypeOf(result),proto,path);
  // Observe the returned async function only after all of its own jobs.
  Object.defineProperty(ctx,"__boundaryPromise",{value:result,configurable:true});
  const capture=new Script(`(() => {
    const record=[];
    __boundaryPromise.then(x=>record.push([true,x]),e=>record.push([false,e]));
    return record;
  })()`).runInContext(ctx,limits);
  delete ctx.__boundaryPromise;
  assert.equal(capture.length,1,path);
  assert.deepEqual([...capture[0]],[true,undefined],path);
  if (inspect) verify(log,big);
  port.postMessage({op:"done"});
}

try { execute(); }
catch (e) { port.postMessage({op:"error",reason:String(e.stack??e)}); }
finally { port.close(); parentPort.close(); }
