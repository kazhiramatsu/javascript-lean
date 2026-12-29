import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { constants, createContext, Script } from "node:vm";
import { validateAtomicPermit } from "./atomic-permit-plan.mjs";

assert.equal(process.env.NODE_OPTIONS,"");
assert.deepEqual(process.execArgv,["--disallow-code-generation-from-strings"]);
const packet=JSON.parse(readFileSync(0,"utf8"));
const plan=validateAtomicPermit(packet);

function fresh() {
  assert.ok(constants.DONT_CONTEXTIFY);
  const ctx=createContext(constants.DONT_CONTEXTIFY,{
    codeGeneration:{strings:false,wasm:false},microtaskMode:"afterEvaluate",
  });
  return (source,filename="nonblocking-control")=>
    new Script(source,{filename}).runInContext(ctx,{timeout:1000});
}

// Synthetic controls are separate from the two pinned Scripts. Even the
// allowed branch has a zero timeout and cannot park indefinitely.
const control=`(allowed=>{
  const ops=Atomics;
  function verify(fn,Constructor) {
    try { fn(); }
    catch (error) {
      return Object.getPrototypeOf(error)===Constructor.prototype &&
        error.constructor===Constructor;
    }
    return false;
  }
  for (const big of [false,true]) {
    const Type=big?BigInt64Array:Int32Array;
    const view=new Type(new SharedArrayBuffer(Type.BYTES_PER_ELEMENT*4));
    const zero=big?0n:0, one=big?1n:1;
    // Permission denial must precede even the mismatched-word path.
    if (allowed) {
      if (ops.wait(view,0,zero,0)!=="timed-out" ||
          ops.wait(view,0,one,0)!=="not-equal") return false;
    } else {
      if (!verify(()=>ops.wait(view,0,zero,0),TypeError) ||
          !verify(()=>ops.wait(view,0,one,0),TypeError)) return false;
    }
    if (!verify(()=>ops.wait(view,4,zero,0),RangeError)) return false;
    // Observe the exact conversions before AgentCanSuspend, and a
    // timeout conversion throwing its own exception before that point.
    let log="";
    const operand=(tag,value)=>({valueOf(){log+=tag;return value;}});
    const waited=()=>ops.wait(view,operand("i",0),operand("v",zero),operand("t",0));
    if (allowed ? waited()!=="timed-out" : !verify(waited,TypeError)) return false;
    if (log!=="ivt") return false;
    const sentinel={};
    try { ops.wait(view,0,zero,{valueOf(){throw sentinel;}}); return false; }
    catch (error) { if (error!==sentinel) return false; }
    const asyncResult=ops.waitAsync(view,0,one,0);
    if (asyncResult.async!==false || asyncResult.value!=="not-equal") return false;
    if (ops.notify(view,0)!==0 || !view.every(x=>x===zero)) return false;
  }
  return typeof process==="undefined" && typeof require==="undefined" &&
    typeof disable==="undefined" && typeof $262==="undefined";
})`;

const baseline=fresh();
assert.equal(baseline(control+"(true)"),true);
const binding=createRequire(import.meta.url)(
  "../target/test262-atomic-permit/"+process.version+"/host.node");
assert.equal(binding.node,process.version);
assert.equal(binding.abi,Number(process.versions.modules));
assert.deepEqual(Object.keys(binding).sort(),["abi","disable","node"]);
assert.throws(()=>binding.disable(true),TypeError);
assert.throws(()=>new binding.disable(),TypeError);
assert.equal(baseline(control+"(true)"),true);
assert.equal(binding.disable(),true);
assert.equal(baseline(control+"(false)"),true);
assert.throws(()=>binding.disable(),TypeError);
assert.equal(fresh()(control+"(false)"),true);

// A closed auxiliary realm records the exact exception thrown by the
// native builtin and passed through the Test262 assertion callback.
const install=`(()=>{
  const ops=Atomics, apply=Reflect.apply;
  const log={type:TypeError,checking:false};
  ops.wait=new Proxy(ops.wait,{
    apply(fn,self,args) {
      if (self!==ops || !log.checking || log.args) throw Error("unexpected wait");
      log.args=args;
      try { return apply(fn,self,args); }
      catch (error) { log.error=error; throw error; }
    }
  });
  assert.throws=new Proxy(assert.throws,{
    apply(fn,self,args) {
      if (self!==assert || log.claim || args.length!==2 || args[0]!==TypeError ||
          typeof args[1]!=="function" || args[1].length!==0) throw Error("unexpected assertion");
      log.checking=true;
      log.claim=args[0];
      const value=apply(fn,self,args);
      log.checking=false;
      log.finished=true;
      return value;
    }
  });
  return log;
})()`;

function execute(observed) {
  const run=fresh();
  const {big,path,mode}=plan;
  const {files,source}=packet;
  for (const [name,body] of files) run(body,name);
  const log=observed?run(install,"nonblocking-instrumentation"):null;
  const body=(mode==="strict"?'"use strict";\n':"")+source;
  assert.equal(run(body,path),undefined,path);
  const view=run(big?"i64a":"i32a");
  const zero=big?0n:0;
  assert.equal(Object.getPrototypeOf(view),run(big?"BigInt64Array.prototype":"Int32Array.prototype"));
  assert.equal(Object.getPrototypeOf(view.buffer),run("SharedArrayBuffer.prototype"));
  assert.equal(view.byteOffset,0);
  assert.equal(view.byteLength,big?32:16);
  assert.equal(view.buffer.byteLength,view.byteLength);
  assert.deepEqual([...view],[zero,zero,zero,zero]);
  if (observed) {
    assert.equal(log.type,run("TypeError"));
    assert.equal(log.claim,log.type);
    assert.equal(log.checking,false);
    assert.equal(log.finished,true);
    assert.equal(log.args.length,4);
    assert.equal(log.args[0],view);
    assert.deepEqual([...log.args].slice(1),[0,zero,0]);
    assert.equal(Object.getPrototypeOf(log.error),log.type.prototype);
    assert.equal(log.error.constructor,log.type);
  }
}

if (plan) {
  execute(false);
  execute(true);
}
process.stdout.write(JSON.stringify({
  action:packet.action,node:process.version,plan,
  controls:["allowed","denied","fresh-denied"],
  plain:plan?1:0,observed:plan?1:0,verified:true
})+"\n");
