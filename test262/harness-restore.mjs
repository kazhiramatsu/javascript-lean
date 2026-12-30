import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/harness/verifyProperty-configurable-object.js",{kind:"configurable-object",
    sha256:"2664f6d9b206dbf5dada57e1d8d80c8d7e89d81c6503fc753cbb404293992929"}],
  ["test/harness/verifyProperty-restore-accessor-symbol.js",{kind:"restore-accessor-symbol",
    sha256:"747114bd978a572868bb6829066be734d058b39fd6cabf001a5ddff6b8a620b8"}],
  ["test/harness/verifyProperty-restore-accessor.js",{kind:"restore-accessor",
    sha256:"c8beff7a4c488960df0970e0b0a28b1825065aff1ff0e38c989f526e717a3d23"}],
  ["test/harness/verifyProperty-restore-symbol.js",{kind:"restore-symbol",
    sha256:"385417a68411d667303674fd5267556ede5469b3c3f3f6d12a34a4b8708374ad"}],
  ["test/harness/verifyProperty-restore.js",{kind:"restore",
    sha256:"86eb4533d6e8a4215af4cbdd64dfb7614bc952ddce98e26d83cfc70080dd40d3"}],
]);

export const restoreFeatures = path => cases.get(path).kind.endsWith("-symbol") ? ["Symbol"] : [];

// Run a fresh Script and intercept the helper's own calls. The caller checks
// both the original descriptor and the observable state after each probe.
export function tracePropertyCalls(ctx,script,path,expected) {
  const events = [];
  let active;
  function trap(key,apply) {
    const d = Object.getOwnPropertyDescriptor(ctx,key);
    Object.defineProperty(ctx,key,{...d,value:new Proxy(d.value,{apply})});
  }
  for (const name of ["isEnumerable","isWritable","isConfigurable","__defineProperty"]) {
    trap(name,(fn,self,args)=>{
      const result = Reflect.apply(fn,self,args);
      assert.ok(active,path);
      assert.equal(args[0],active.args[0],path);
      assert.equal(args[1],active.args[1],path);
      active.steps.push({name,result,descriptor:Object.getOwnPropertyDescriptor(args[0],args[1])});
      return result;
    });
  }
  trap("verifyProperty",(fn,self,args)=>{
    assert.equal(active,undefined,path);
    const [obj,key] = args;
    const event = {args,before:args.length>2?Object.getOwnPropertyDescriptor(obj,key):undefined,steps:[]};
    events.push(event);
    active = event;
    try {
      event.result = Reflect.apply(fn,self,args);
      return event.result;
    } catch (error) {
      event.error = error;
      throw error;
    } finally {
      active = undefined;
      if (args.length>2) event.after = Object.getOwnPropertyDescriptor(obj,key);
    }
  });
  assert.equal(script.runInContext(ctx,{timeout:1200}),expected,path);
  assert.equal(active,undefined,path);
  return events;
}

function observe(ctx,path,kind) {
  const global = ctx.globalThis;
  if (kind==="configurable-object") return result => {
    assert.equal(result,true,path);
    assert.equal(Object.hasOwn(global,"Object"),false,path);
  };
  return result => {
    assert.equal(result,undefined,path);
    const d = Object.getOwnPropertyDescriptor(ctx.obj,ctx.prop);
    assert.equal(d.enumerable,true,path);
    assert.equal(d.configurable,true,path);
    if (kind.startsWith("restore-accessor")) {
      assert.equal(d.get,ctx.desc.get,path);
      assert.equal(d.set,ctx.desc.set,path);
      assert.notEqual(d.get,d.set,path);
    } else {
      assert.equal(d.writable,true,path);
      assert.equal(d.value,42,path);
    }
  };
}

export const harnessRestore = makeObserver(cases,(ctx,row,_mode,{kind}) => observe(ctx,row.path,kind));

export function traceHarnessRestore(ctx,script,path) {
  const {kind} = cases.get(path);
  const global = ctx.globalThis;
  const object = global.Object;
  const globalCase = kind==="configurable-object";
  const events = tracePropertyCalls(ctx,script,path,globalCase?true:undefined);
  const accessor = kind.startsWith("restore-accessor");
  assert.equal(events.length,globalCase?1:2,path);
  if (!globalCase) {
    assert.notEqual(events[0].args[0],events[1].args[0],path);
    assert.equal(events[1].args[0],ctx.obj,path);
    if (kind.endsWith("-symbol")) {
      assert.equal(typeof ctx.prop,"symbol",path);
      assert.equal(ctx.prop.description,"1",path);
    } else assert.equal(ctx.prop,"prop",path);
  }
  for (const [i,{args,steps,before,after,result}] of events.entries()) {
    assert.equal(args.length,3+i,path);
    assert.equal(args[1],globalCase?"Object":ctx.prop,path);
    assert.equal(result,true,path);
    const phases = globalCase ? [] : accessor ? ["isEnumerable"] : ["isEnumerable","isWritable"];
    phases.push("isConfigurable");
    if (i) phases.push("__defineProperty");
    assert.deepEqual(steps.map(s=>s.name),phases,path);
    if (globalCase) {
      assert.equal(args[0],global,path);
      assert.deepEqual(before,{value:object,writable:true,enumerable:false,configurable:true},path);
    } else {
      assert.equal(args[2],ctx.desc,path);
      assert.deepEqual(before,{...ctx.desc},path);
    }
    for (const {name,result:answer,descriptor} of steps) {
      assert.equal(answer,name==="__defineProperty"?args[0]:true,path);
      assert.deepEqual(descriptor,name==="isConfigurable"?undefined:before,path);
    }
    if (i) assert.equal(args[3].restore,true,path);
    assert.deepEqual(after,i?before:undefined,path);
  }
}
