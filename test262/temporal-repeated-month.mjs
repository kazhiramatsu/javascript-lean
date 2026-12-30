import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

export const repeatedMonth = "test/built-ins/Temporal/Duration/from/argument-string-invalid.js";
const hash = "cb4615d0d4a46eb34526d3e6941123a7e61c0812710cc5ec0e8b0c4ac79c97ac";

export function validateRepeatedMonth(row,profile) {
  assert.deepEqual([row.path,row.sha256,profile,row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    [repeatedMonth,hash,"temporalRejectText","positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],row.path);
}

function failedAssertion(ctx) {
  const proto = new Script("Test262Error.prototype").runInContext(ctx,{timeout:1000});
  return error => Object.getPrototypeOf(error) === proto &&
    error.message === "Expected a RangeError to be thrown but no exception was thrown at all";
}

export function observeRepeatedMonth(row,script,ctx,fresh) {
  const {path} = row;
  assert.throws(()=>script.runInContext(ctx,{timeout:1000}),failedAssertion(ctx),path);

  // Only the final assertion fails. Every preceding conversion must throw
  // a fresh RangeError in this realm, including all earlier month cases.
  const calls = [], errors = new Set(), ctor = fresh.Temporal.Duration;
  let accepted;
  wrap(ctor,"from",(fn,self,args)=>{
    assert.equal(self,ctor,path);
    assert.equal(args.length,1,path);
    const [x] = args;
    assert.equal(typeof x,"string",path);
    calls.push(x);
    if (x === "P1M2M") {
      assert.equal(accepted,undefined,path);
      accepted = Reflect.apply(fn,self,args);
      return accepted;
    }
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      assert.equal(Object.getPrototypeOf(error),fresh.RangeError.prototype,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      throw error;
    }
    assert.fail("unexpected normal duration conversion of "+x);
  });
  assert.throws(()=>script.runInContext(fresh,{timeout:1000}),failedAssertion(fresh),path);
  const inputs = Array.from(new Script("tests").runInContext(fresh,{timeout:1000}));
  assert.deepEqual(calls,inputs,path);
  assert.equal(calls.at(-1),"P1M2M",path);
  assert.equal(errors.size,41,path);
  assert.equal(Object.getPrototypeOf(accepted),ctor.prototype,path);
  assert.equal(accepted.months,2,path);
  assert.equal(accepted.toString(),"P2M",path);
}
