import assert from "node:assert/strict";
import { parentPort, workerData } from "node:worker_threads";
import { createContext, Script } from "node:vm";
import { runBlockingWorker } from "./atomic-blocking-channel.mjs";
import { identifyChild, expected } from "./atomic-window-meta.mjs";

const limits={timeout:5000};
const install=new Script(`host=>{
  const agent={};
  for (const name of ["report","leaving"]) {
    agent[name]=(...args)=>host[name](...args);
  }
  globalThis.$262={agent};
}`,{filename:"atomic-window-worker-install.js"});

// Only the extra observation realm gets probes. The same operand and original
// methods reach both built-ins. Accessors record the ordinary lookup order and
// the receiver used for calls, then the own descriptors are restored.
const observe=new Script(`(()=>{
  const ops=Atomics,proto=Int32Array.prototype,object=Object.prototype;
  const descriptor=Object.getOwnPropertyDescriptor,define=Object.defineProperty;
  const apply=Reflect.apply, own=Object.hasOwn, inspect=Object.getPrototypeOf;
  const log=[];
  function operand(value,log,invoke) {
    if (typeof value!=="object") return invoke();
    if (inspect(value)!==object || Symbol.toPrimitive in value) throw Error("index prototype");
    const original=[];
    try {
      for (const key of [Symbol.toPrimitive,"valueOf","toString"]) {
        const descriptor0=descriptor(value,key);
        if (!descriptor0 && key!==Symbol.toPrimitive) continue;
        if (descriptor0 && (!descriptor0.configurable || !own(descriptor0,"value"))) {
          throw Error("descriptor");
        }
        original.push([key,descriptor0]);
        const method=descriptor0?.value;
        const asKey=key===Symbol.toPrimitive?"exotic":key;
        const visible=typeof method!=="function"?method:new Proxy(method,{
          apply(fn,self,args) {
            if (self!==value || args.length!==0) throw Error("index receiver");
            const result=apply(fn,self,args);
            log.push("call",result);
            return result;
          }
        });
        define(value,key,{configurable:true,enumerable:!!descriptor0?.enumerable,get(){
          if (this!==value) throw Error("index lookup");
          log.push(asKey);
          return visible;
        }});
      }
      return invoke();
    } finally {
      for (const [key,old] of original) {
        if (old) define(value,key,old);
        else delete value[key];
      }
    }
  }
  function wrap(obj,name) {
    obj[name]=new Proxy(obj[name],{
      apply(fn,self,args) {
        const fill=name==="fill";
        if (!fill && self!==ops) throw Error("Atomics receiver");
        const array=fill?self:args[0];
        if (inspect(array)!==proto || array.length!==20) throw Error("view");
        const before=[...array],calls=[];
        const invoke=()=>apply(fn,self,args);
        const result=fill?invoke():operand(args[1],calls,invoke);
        log.push({name,array,args,before,calls,result,after:[...array]});
        return result;
      }
    });
  }
  wrap(proto,"fill");
  wrap(ops,"store");
  wrap(ops,"wait");
  return log;
})()`,{filename:"atomic-window-worker-observe.js"});

function contents(slot=-1) {
  return Array.from({length:20},(_,i)=>i===slot?37:0);
}

function verify(log,view,path) {
  assert.equal(log.length,17,path);
  const zero=contents();
  function row(i,name,pre,post,result,calls) {
    const op=log[i];
    assert.equal(op.name,name,path);
    assert.equal(op.array,view,path);
    assert.deepEqual([...op.before],pre,path);
    assert.deepEqual([...op.after],post,path);
    assert.deepEqual([...op.calls],calls,path);
    assert.equal(op.result,result,path);
    if (name==="fill") assert.deepEqual([...op.args],[0],path);
    else assert.equal(op.args[0],view,path);
    return op.args;
  }
  assert.deepEqual([...row(0,"wait",zero,zero,"timed-out",[])].slice(1),[0,0,0],path);
  assert.deepEqual([...row(1,"wait",zero,zero,"not-equal",[])].slice(1),[0,37,0],path);
  let prior=zero;
  for (let j=0;j<5;++j) {
    const start=2+3*j;
    const after=contents(j===2?19:0);
    const calls=j<3?[]:j===3?["exotic","valueOf","call",0]:
      ["exotic","valueOf","toString","call","0"];
    row(start,"fill",prior,zero,view,[]);
    const store=row(start+1,"store",zero,after,37,calls);
    const wait=row(start+2,"wait",after,after,"not-equal",calls);
    assert.equal(store.length,3,path);
    assert.equal(wait.length,3,path);
    assert.equal(store[1],wait[1],path);
    assert.equal(store[2],37,path);
    assert.equal(wait[2],0,path);
    if (j<3) assert.equal(store[1],[-0,"-0",19][j],path);
    else {
      const x=store[1];
      assert.deepEqual(Object.keys(x),j===3?["valueOf"]:["toString","valueOf"],path);
      if (j===3) assert.equal(typeof x.valueOf,"function",path);
      else {
        assert.equal(typeof x.toString,"function",path);
        assert.equal(x.valueOf,false,path);
      }
    }
    prior=after;
  }
}

async function run({receive,write}) {
  const {path,id,mode,code,port}=workerData;
  identifyChild(path,id,code);
  assert.ok(mode==="plain" || mode==="observed",path);
  const ctx=createContext({},{
    microtaskMode:"afterEvaluate",codeGeneration:{strings:false,wasm:false}
  });
  const limit=new Script("Atomics.wait(new Int32Array(new SharedArrayBuffer(4)),0,0,0)");
  assert.equal(limit.runInContext(ctx,limits),"timed-out",path);
  let left=false,reports=0;
  const log=mode==="observed"?observe.runInContext(ctx,limits):null;
  install.runInContext(ctx,limits)({
    report(value) {
      assert.equal(arguments.length,1,path);
      assert.ok(!left && reports<expected.length,path);
      assert.equal(value,expected[reports],path);
      if (log) assert.equal(log.length,[1,2,5,8,11,14,17,17][reports],path);
      reports++;
      write(value);
    },
    leaving() {
      assert.equal(arguments.length,0,path);
      assert.equal(left,false,path);
      assert.equal(reports,expected.length,path);
      left=true;
    }
  });
  const {id:key,buffer}=await receive();
  assert.equal(key,0,path);
  assert.ok(buffer instanceof SharedArrayBuffer,path);
  assert.equal(buffer.byteLength,0,path);
  port.postMessage({op:"entered",data:{id,mode}});
  assert.equal(new Script(code,{filename:path+"#agent"}).runInContext(ctx,limits),undefined,path);
  assert.ok(left,path);
  const {view,sab,ab,good_indices:arrows}=ctx;
  assert.equal(new Script("view instanceof Int32Array && sab instanceof SharedArrayBuffer && ab instanceof ArrayBuffer").runInContext(ctx,limits),true,path);
  assert.equal(arrows.length,5,path);
  assert.equal(view.buffer,sab,path);
  assert.equal(sab.byteLength,1024,path);
  assert.equal(ab.byteLength,16,path);
  assert.equal(view.byteOffset,32,path);
  assert.equal(view.byteLength,80,path);
  assert.deepEqual([...view],contents(0),path);
  const outer=new Int32Array(sab);
  assert.ok(outer.subarray(0,8).every(n=>n===0),path);
  assert.ok(outer.subarray(28).every(n=>n===0),path);
  assert.ok(new Int32Array(ab).every(n=>n===0),path);
  if (log) verify(log,view,path);
  return {reports,left};
}

try { await runBlockingWorker(workerData,run); }
finally { parentPort.close(); }
