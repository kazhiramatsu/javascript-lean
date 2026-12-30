import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

const cases = new Map([
  ["test/harness/isConstructor.js",{"sha256":"403db6235827701e31eaccb8087037d90a2bccf09677f882ee429ed8385cb97d","kind":"constructor","probes":15,"profile":"harnessConstruct","early":9,"probesOnFunctions":5}],
]);

export function requireConstructHelpers(harness) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("isConstructor.js")),"68e1a3e4565a8d33ea7fc918627fbbf446bcf14d7a939777616b2b545a5e7d32");
}
function prepare(ctx,{path}) {
  assert.equal(typeof ctx.isConstructor,"function",path);
  return result => assert.equal(result,undefined,path);
}
export const harnessConstruct=makeObserver(cases,prepare);

function intercept(target,name,apply) {
  const descriptor = Object.getOwnPropertyDescriptor(target,name);
  assert.equal(descriptor.writable,true,name);
  Object.defineProperty(target,name,{...descriptor,value:new Proxy(descriptor.value,{apply})});
  return () => Object.defineProperty(target,name,descriptor);
}

// Validate *after* the helper has returned. Its catch-all handler must never swallow a monitor failure.
function record(events,fn,self,args) {
  const call={self,args:[...args]};
  events.push(call);
  try { call.answer=Reflect.apply(fn,self,args); return call.answer; }
  catch (error) { call.error=error; throw error; }
}

export function traceHarnessConstruct(ctx,script,path) {
  const spec=cases.get(path);
  const finish=prepare(ctx,{path});
  const restore=[],calls=[],constructs=[];
  const {Array: A,Function: F,Object: O,Reflect: R,Test262Error,TypeError}=ctx;
  const string=F.prototype.toString;
  try {
    restore.push(intercept(R,"construct",(...xs)=>record(constructs,...xs)));
    restore.push(intercept(ctx,"isConstructor",(fn,self,args)=>{
      const start=constructs.length;
      try { return record(calls,fn,self,args); }
      finally { calls.at(-1).range=[start,constructs.length]; }
    }));
    finish(script.runInContext(ctx,{timeout:1000}));
  } finally { for (const undo of restore.reverse()) undo(); }
  assert.equal(calls.length,spec.early+spec.probesOnFunctions,path);
  assert.equal(constructs.length,spec.probesOnFunctions,path);
  const primitives=[undefined,undefined,null,123,true,false,"string"];
  const errors=new Set(),targets=new Set(),lists=new Set();
  for (const [i,call] of calls.entries()) {
    assert.equal(call.args.length,i===0 ? 0 : 1,path);
    const [x]=call.args;
    if (i<spec.early) {
      if (i<primitives.length) assert.equal(x,primitives[i],path);
      else {
        assert.equal(Object.getPrototypeOf(x),i===7?O.prototype:A.prototype,path);
        assert.equal(Array.isArray(x),i===8,path);
        assert.deepEqual(Reflect.ownKeys(x),i===7?[]:["length"],path);
      }
      assert.deepEqual(call.range,[0,0],path);
      assert.equal(Object.getPrototypeOf(call.error),Test262Error.prototype,path);
      assert.equal(call.error.constructor,Test262Error,path);
      assert.equal(call.error.message,"isConstructor invoked with a non-function value",path);
      errors.add(call.error);
      continue;
    }
    const j=i-spec.early;
    const expected=[true,false,false,true,false][j];
    assert.deepEqual(call.range,[j,j+1],path);
    assert.equal(typeof x,"function",path);
    if (j<3) assert.equal(Reflect.apply(string,x,[]),["function(){}","function*(){}","() => {}"][j],path);
    else assert.equal(x,j===3?A:A.prototype.map,path);
    assert.equal("error" in call,false,path);
    assert.equal(call.answer,expected,path);
    const probe=constructs[j];
    assert.equal(probe.self,R,path);
    assert.equal(probe.args.length,3,path);
    const [target,list,newTarget]=probe.args;
    assert.equal(newTarget,x,path);
    assert.equal(Object.getPrototypeOf(target),F.prototype,path);
    assert.equal(Reflect.apply(string,target,[]),"function(){}",path);
    assert.equal(Array.isArray(list),true,path);
    assert.equal(Object.getPrototypeOf(list),A.prototype,path);
    assert.equal(list.length,0,path);
    targets.add(target); lists.add(list);
    if (expected) {
      assert.equal(Object.getPrototypeOf(probe.answer),x.prototype,path);
      assert.equal(Array.isArray(probe.answer),false,path);
    } else {
      assert.equal(Object.getPrototypeOf(probe.error),TypeError.prototype,path);
      assert.equal(probe.error.constructor,TypeError,path);
      errors.add(probe.error);
    }
  }
  assert.equal(errors.size,spec.early+3,path);
  assert.equal(targets.size,spec.probesOnFunctions,path);
  assert.equal(lists.size,spec.probesOnFunctions,path);
}
