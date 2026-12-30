import assert from "node:assert/strict";
import { monitorBags, expectedReads } from "./temporal-bag-events.mjs";

const request = /^test\/built-ins\/Temporal\/Duration\/(from|prototype\/with)\/order-of-operations\.js$/;
export function durationEventsSite(path) {
  const hit = request.exec(path);
  if (!hit) return;
  return {update:hit[1] !== "from",features:["Temporal"],profile:"temporalDurationEvents"};
}

const fields = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const ordered = [...fields].sort();

export function observeDurationEvents(row,script,ctx) {
  const {path} = row, {update} = durationEventsSite(path);
  const monitor = monitorBags(ctx,path);
  const {T,H,bags,events,comparisons} = monitor;
  const [owner,key] = update ? [T.Duration.prototype,"with"] : [T.Duration,"from"];
  let result, checked = false;
  owner[key] = new Proxy(owner[key],{
    apply(fn,self,args) {
      assert.equal(result,undefined,path);
      if (update) assert.equal(Object.getPrototypeOf(self),owner,path);
      else assert.equal(self,owner,path);
      assert.equal(bags.length,1,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],bags[0].proxy,path);
      assert.equal(events.length,0,path);
      result = Reflect.apply(fn,self,args);
      assert.notEqual(result,self,path);
      assert.equal(Object.getPrototypeOf(result),T.Duration.prototype,path);
      assert.deepEqual(events,expectedReads(bags[0],ordered,"valueOf"),path);
      return result;
    },
  });
  H.assertDuration = new Proxy(H.assertDuration,{
    apply(fn,self,args) {
      assert.ok(result && !checked,path);
      assert.equal(args[0],result,path);
      for (const [i,k] of fields.entries()) {
        assert.equal(result[k],bags[0].raw[k],path);
        assert.equal(args[i+1],result[k],path);
      }
      checked = true;
      return Reflect.apply(fn,self,args);
    },
  });
  script.runInContext(ctx,{timeout:1000});
  assert.ok(checked,path);
  assert.equal(comparisons.length,1,path);
  assert.equal(events.length,0,path);
}
