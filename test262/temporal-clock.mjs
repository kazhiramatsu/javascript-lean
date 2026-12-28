import assert from "node:assert/strict";
import { Script } from "node:vm";

const read = new Script("({D:Date, now:Temporal.Now, I:Temporal.Instant, err:Test262Error})");
const readValues = new Script("[nowBefore, seconds, nowAfter]");
const timeout = {timeout:1000};
const limit = 8640000000000000;

export function clockVerdict(values) {
  assert.equal(values.length,3);
  for (const x of values) {
    assert.ok(Number.isSafeInteger(x) && !Object.is(x,-0) && Math.abs(x) <= limit);
  }
  const [before,sample,after] = values;
  return sample < before ? "seconds >= nowBefore" : sample > after ? "seconds <= nowAfter" : null;
}

// A diagnostic may observe either assertion failing. Bind its particular
// failure to the values the Script actually stored. Never assume that a
// Date call before or after the Script bounds a different execution.
function one(path,script,ctx,inspect) {
  const {D,now,I,err} = read.runInContext(ctx,timeout);
  const trace = [];
  if (inspect) {
    D.now = new Proxy(D.now,{apply(fn,self,args) {
      assert.equal(self,D,path);
      assert.equal(args.length,0,path);
      assert.ok(trace.length === 0 || trace.length === 2,path);
      const ms = Reflect.apply(fn,self,args);
      trace.push(ms);
      return ms;
    }});
    now.instant = new Proxy(now.instant,{apply(fn,self,args) {
      assert.equal(self,now,path);
      assert.equal(args.length,0,path);
      assert.equal(trace.length,1,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(result),I.prototype,path);
      const ns = result.epochNanoseconds;
      assert.equal(typeof ns,"bigint",path);
      assert.ok(-8640000000000000000000n <= ns && ns <= 8640000000000000000000n,path);
      trace.push(Number(ns / 1000000n));
      return result;
    }});
  }
  let thrown = null;
  try {
    script.runInContext(ctx,timeout);
  } catch (e) {
    assert.equal(Object.getPrototypeOf(e),err.prototype,path);
    thrown = e;
  }
  const values = [...readValues.runInContext(ctx,timeout)];
  if (inspect) assert.deepEqual(values,trace,path);
  const fault = clockVerdict(values);
  if (fault === null) assert.equal(thrown,null,path);
  else {
    assert.ok(thrown,path);
    assert.ok(thrown.message.includes("("+fault+")"),path);
  }
  return now;
}

export function observeClock({path},script,original,ctx) {
  assert.notEqual(one(path,script,original,false),one(path,script,ctx,true),path);
}
