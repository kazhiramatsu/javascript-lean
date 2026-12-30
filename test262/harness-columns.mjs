import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

const cases = new Map([
  ["test/harness/byteConversionValues.js",{"sha256":"5ccd81980a4061784376f3b6f5ac501b92e60b8e4845fd562f93c371bf46b19f","kind":"length","probes":10,"profile":"harnessColumns"}],
]);

export function requireColumnHelpers(harness) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("byteConversionValues.js")),
    "33d19f8bec615dcaf7a99298035df4f7155fe371ff33e54fef2fdb78b658c3da");
}
const names = ["Float32","Float64","Int8","Int16","Int32","Uint8","Uint16","Uint32","Uint8Clamped"];
function prepare(ctx,{path}) {
  const {values,expected} = ctx.byteConversionValues;
  const all = [...names,"Float16"];
  assert.deepEqual(Object.keys(expected).sort(),all.toSorted(),path);
  const columns = [values,...all.map(k => expected[k])];
  assert.equal(new Set(columns).size,columns.length,path);
  for (const a of columns) {
    assert.equal(Array.isArray(a),true,path);
    assert.equal(a.length,56,path);
    for (let i=0;i<56;i++) assert.ok(Object.hasOwn(a,i),path);
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.values,values,path);
    assert.equal(ctx.expected,expected,path);
  };
}
export const harnessColumns = makeObserver(cases,prepare);

function intercept(target,name,apply) {
  const descriptor = Object.getOwnPropertyDescriptor(target,name);
  assert.equal(descriptor.writable,true,name);
  Object.defineProperty(target,name,{...descriptor,value:new Proxy(descriptor.value,{apply})});
  return () => Object.defineProperty(target,name,descriptor);
}

export function traceHarnessColumns(ctx,script,path) {
  const finish = prepare(ctx,{path});
  const calls = [];
  function watch(op) {
    return (fn,self,args) => {
      calls.push([op,...args]);
      return Reflect.apply(fn,self,args);
    };
  }
  const restore=[];
  try {
    restore.push(intercept(ctx,"assert",watch("truth")));
    restore.push(intercept(ctx.assert,"sameValue",watch("same")));
    finish(script.runInContext(ctx,{timeout:1000}));
    assert.deepEqual(calls,[["truth",true],...names.map(k => ["same",56,56,k])],path);
  } finally {
    for (const undo of restore.reverse()) undo();
  }
}
