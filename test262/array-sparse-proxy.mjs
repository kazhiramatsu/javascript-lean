import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned, scripts } from "./function-checked.mjs";

const profile = "arraySparseProxy";
const file = "test/built-ins/Array/prototype/reverse/length-exceeding-integer-limit-with-proxy.js";
const spec = {profile,sha256:"3a0c20b30f84e807e3baf56594a93a942c417318838ff03758d3d4966a5a37b4"};
const top = Number.MAX_SAFE_INTEGER;
const names = ["getOwnPropertyDescriptor","defineProperty","has","get","set","deleteProperty"];
const labels = ["GetOwnPropertyDescriptor","DefineProperty","Has","Get","Set","Delete"];

// Share harness and source pinning only. Each consumer supplies the
// observation on an independent pristine and an instrumented realm.
export function sparseTraps(path,info,features,observe) {
  const modes = ["sloppy","strict"];
  const includes = ["compareArray.js","proxyTrapsHelper.js"];
  const helpers = new Map([...scripts,
    ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
    ["proxyTrapsHelper.js","0fb687804ab799e320c5dc4a0d4316162e6a14c286873405d881a151cb15787a"]
  ]);
  const {verifyEval,requireSource,trace} = pinned(new Map([[path,info]]),
    new Map([[info.profile,{modes,flags:[],includes}]]),helpers);
  function validate(row,name) {
    assert.deepEqual([row.path,name,row.sha256,row.phase,row.type,row.modes,row.features,
      row.flags,row.includes,row.harness],
      [path,info.profile,info.sha256,"positive",null,modes,features,[],includes,[...helpers.keys()]],path);
  }
  function run({row,profile:name,source},harness) {
    validate(row,name);
    assert.equal(verifyEval(row,name,harness),false,path);
    requireSource(row,info,source);
    for (const mode of row.modes) {
      trace(row,mode,info,source,ctx=>observe(ctx,false));
      trace(row,mode,info,source,ctx=>{
        assert.equal(new Script("2 ** 53").runInContext(ctx,{timeout:1000}),9007199254740992,path);
        return observe(ctx,true);
      });
    }
    return row.modes.length;
  }
  return {validate,run};
}

// The original helper supplies the unknown-trap throwers. It receives
// exactly the same override names and is called once per source handler.
export function trapClosure(ctx,path,handler) {
  let count = 0;
  ctx.allowProxyTraps = new Proxy(ctx.allowProxyTraps,{apply(fn,self,args) {
    assert.equal(args.length,1,path);
    const overrides = args[0], plan = handler(count++);
    assert.deepEqual(Object.keys(overrides),plan.names,path);
    let installed;
    for (const name of plan.names) {
      overrides[name] = new Proxy(overrides[name],{apply(f,receiver,params) {
        assert.equal(receiver,installed,path);
        return plan.observe(name,params,()=>Reflect.apply(f,receiver,params));
      }});
    }
    installed = Reflect.apply(fn,self,args);
    return installed;
  }});
  return () => count;
}

const expected = [];
const record = (...entries) => expected.push(...entries);
const probe = (i,found=true) => {
  record("Has:"+i);
  if (found) record("Get:"+i);
};
const write = i => record("Set:"+i,"GetOwnPropertyDescriptor:"+i,"DefineProperty:"+i);
record("Get:length");
probe(0); probe(top-1); write(0); write(top-1);
probe(1,false); probe(top-2,false);
probe(2); probe(top-3,false); record("Delete:2"); write(top-3);
probe(3,false); probe(top-4); write(3); record("Delete:"+(top-4));
probe(4);

function observe(ctx,monitored) {
  let calls, thrown, finished = 0, position = 0;
  const current = new Map([[0,"zero"],[2,"two"],[top-4,"2**53-5"],[top-1,"2**53-2"]]);
  const writes = new Map([[0,"2**53-2"],[top-1,"zero"],[top-3,"two"],[3,"2**53-5"]]);
  const inspect = (name,args,original) => {
    const [target,key,v,r] = args;
    assert.equal(target,ctx.arrayLike,file);
    const id = names.indexOf(name);
    assert.equal(args.length,[2,3,2,3,4,2][id],file);
    assert.equal(typeof key,"string",file);
    assert.equal(ctx.traps.length,position,file);
    assert.equal(labels[id]+":"+key,expected[position++],file);
    const index = Number(key);
    if (name === "get") {
      assert.equal(v,ctx.proxy,file);
      if (key === "4") {
        try { return original(); }
        catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.StopReverse.prototype,file);
          thrown = error;
          throw error;
        }
      }
    }
    if (name === "set") {
      assert.equal(v,writes.get(index),file);
      assert.equal(r,ctx.proxy,file);
    }
    if (name === "defineProperty") {
      const value = writes.get(index);
      assert.deepEqual({...v},current.has(index) ? {value} :
        {value,writable:true,enumerable:true,configurable:true},file);
    }
    const out = original();
    if (name === "get") assert.equal(out,key === "length" ? 9007199254740994 : current.get(index),file);
    else if (name === "has") assert.equal(out,index === 4 || current.has(index),file);
    else if (name === "getOwnPropertyDescriptor") {
      if (!current.has(index)) assert.equal(out,undefined,file);
      else assert.deepEqual({...out},{value:current.get(index),writable:true,enumerable:true,
        configurable:true},file);
    } else {
      assert.equal(out,true,file);
      if (name === "defineProperty") current.set(index,writes.get(index));
      if (name === "deleteProperty") assert.ok(current.delete(index),file);
    }
    return out;
  };
  if (monitored) {
    calls = trapClosure(ctx,file,()=>({names,observe:inspect}));
    const proto = ctx.Array.prototype;
    proto.reverse = new Proxy(proto.reverse,{apply(fn,self,args) {
      assert.equal(self,ctx.proxy,file);
      assert.equal(args.length,0,file);
      try { return Reflect.apply(fn,self,args); }
      catch (error) {
        assert.equal(error,thrown,file);
        finished++;
        throw error;
      }
    }});
  }
  return result=>{
    assert.equal(result,undefined,file);
    assert.deepEqual(Array.from(ctx.traps),expected,file);
    const o = ctx.arrayLike;
    assert.equal(o.length,9007199254740994,file);
    for (const [i,value] of writes) assert.equal(o[i],value,file);
    for (const i of [1,2,top-2,top-4]) assert.equal(i in o,false,file);
    if (monitored) {
      assert.equal(position,expected.length,file);
      assert.equal(calls(),1,file);
      assert.equal(finished,1,file);
    }
  };
}

export const {validate:validateArraySparseProxy,run:observeArraySparseProxy} =
  sparseTraps(file,spec,["exponentiation"],observe);
