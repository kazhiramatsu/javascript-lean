import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

import { dateConstants } from "./date-constants.mjs";
const cases = new Map([
  ["test/harness/dateConstants.js",{"sha256":"4231b8b2401f983ff87e9c2f06212d0676e28fbf1e5d249727a44c70312b1ff2","kind":"constants","probes":8,"profile":"harnessDates"}],
]);

const fields=[
  ["date_1899_end",-2208988800001],
  ["date_1900_start",-2208988800000],
  ["date_1969_end",-1],
  ["date_1970_start",0],
  ["date_1999_end",946684799999],
  ["date_2000_start",946684800000],
  ["date_2099_end",4102444799999],
  ["date_2100_start",4102444800000],
];
export function requireHarnessDates(harness) {
  requireAssertionHelpers(harness);
  dateConstants(harness);
}
function fieldsMatch(ctx,path) {
  for (const [key,x] of fields) {
    const d=Object.getOwnPropertyDescriptor(ctx,key);
    assert.equal(d.value,x,path);
    assert.equal(Number.isSafeInteger(d.value),true,path);
  }
  assert.equal(ctx.start_of_time,-8640000000000000,path);
  assert.equal(ctx.end_of_time,8640000000000000,path);
}
function prepare(ctx,{path}) {
  fieldsMatch(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    fieldsMatch(ctx,path);
  };
}
export const harnessDates=makeObserver(cases,prepare);

function intercept(target,name,apply) {
  const descriptor = Object.getOwnPropertyDescriptor(target,name);
  assert.equal(descriptor.writable,true,name);
  Object.defineProperty(target,name,{...descriptor,value:new Proxy(descriptor.value,{apply})});
  return () => Object.defineProperty(target,name,descriptor);
}

export function traceHarnessDates(ctx,script,path) {
  const finish=prepare(ctx,{path});
  const calls=[];
  const undo=intercept(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    calls.push([...args]);
    return Reflect.apply(fn,self,args);
  });
  try {
    finish(script.runInContext(ctx,{timeout:1000}));
    assert.deepEqual(calls,fields.map(([,x])=>[x,x]),path);
  } finally {
    undo();
  }
}
