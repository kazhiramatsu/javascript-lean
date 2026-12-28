import assert from "node:assert/strict";
import { inspectAsync } from "./iterator-inspection.mjs";
import { fromAsyncRoot as root, pinnedAsync } from "./iterator-async-metadata.mjs";

const target = root+"returns-promise.js";
const hash = "bc060ffe335680c5e1dac6c5e7feff97c0814b89e5e44f54e27024dda47c3157";
export function twinProfile(path) {
  if (path === target) return "asyncIteratorTwin";
}
export function twinMetadata(row,profile,source) {
  assert.ok(row.path === target && twinProfile(row.path) === profile,row.path);
  pinnedAsync(row,source,hash,["asyncHelpers.js"]);
}

export function monitorTwin(ctx,path) {
  const {R,watch,promise,value} = inspectAsync(ctx,path);
  const replies = [], inputs = [];
  let reports = 0, mapped = 0, cause;
  watch(R.Array,"fromAsync",(fn,self,args) => {
    assert.equal(self,R.Array,path);
    assert.equal(args.length,replies.length+1,path);
    inputs.push(args[0]);
    assert.deepEqual([...args[0]],[0,1,2],path);
    if (args.length === 2) args[1] = new Proxy(args[1],{apply(map,receiver,values) {
      assert.equal(replies.length,2,path);
      assert.equal(mapped++,0,path);
      assert.deepEqual([...values],[0,0],path);
      try { return Reflect.apply(map,receiver,values); }
      catch (e) { cause = e; throw e; }
    }});
    const reply = promise(Reflect.apply(fn,self,args));
    replies.push(reply);
    return reply;
  });
  watch(ctx,"$DONE",(fn,self,args) => {
    assert.equal(args.length,0,path);
    reports++;
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([reports,replies.length,mapped],[1,2,1],path);
    assert.notEqual(replies[0],replies[1],path);
    const output = value(replies[0]);
    assert.equal(Object.getPrototypeOf(output),R.Array.prototype,path);
    assert.deepEqual([...output],[0,1,2],path);
    assert.equal(new Set([...inputs,output]).size,3,path);
    assert.equal(Object.getPrototypeOf(cause),R.Test262Error.prototype,path);
    assert.equal(value(replies[1],"rejected"),cause,path);
  };
}
