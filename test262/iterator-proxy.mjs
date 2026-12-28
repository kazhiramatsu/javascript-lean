import assert from "node:assert/strict";
import { types } from "node:util";
import { inspectAsync } from "./iterator-inspection.mjs";
import { fromAsyncRoot as root, pinnedAsync } from "./iterator-async-metadata.mjs";

const target = root+"this-constructor-operations.js";
const hash = "b144285fabadd5a8fd1c0a4441f14c2ee1252d5c011d95dabb8903ec2eccb987";
export function proxyProfile(path) {
  if (path === target) return "asyncIteratorProxy";
}
export function proxyMetadata(row,profile,source) {
  assert.ok(row.path === target && proxyProfile(row.path) === profile,row.path);
  pinnedAsync(row,source,hash,["compareArray.js","asyncHelpers.js"]);
}

const expected = ["construct MyArray","defineProperty A[0]","defineProperty A[1]","set A.length"];

// The uninstrumented Script has already run. Compare its log with the
// actual constructor arguments, descriptor flags and proxy receivers.
export function monitorProxy(ctx,path) {
  const {R,watch,promise,value} = inspectAsync(ctx,path);
  const replies = [], traces = [], objects = [];
  let reports = 0, log, checks = 0, resets = 0, ctor;
  ctx.Proxy = new Proxy(ctx.Proxy,{construct(fn,args) {
    const [object,traps] = args;
    const trace = traces.at(-1);
    assert.equal(Object.getPrototypeOf(object),null,path);
    assert.deepEqual(Reflect.ownKeys(object),[],path);
    const record = {object};
    watch(traps,"defineProperty",(apply,self,a) => {
      assert.equal(self,traps,path);
      assert.equal(a.length,3,path);
      const [source,key,d] = a;
      assert.equal(source,object,path);
      assert.equal(key,String(trace.length-1),path);
      assert.deepEqual({...d},{value:Number(key)+1,writable:true,enumerable:true,configurable:true},path);
      trace.push("defineProperty A["+key+"]");
      const answer = Reflect.apply(apply,self,a);
      assert.equal(answer,true,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(source,key),{...d},path);
      return answer;
    });
    watch(traps,"set",(apply,self,a) => {
      assert.equal(self,traps,path);
      assert.equal(a.length,4,path);
      assert.equal(a[0],object,path);
      assert.deepEqual([a[1],a[2]],["length",2],path);
      assert.equal(a[3],record.proxy,path);
      trace.push("set A.length");
      const answer = Reflect.apply(apply,self,a);
      assert.equal(answer,true,path);
      return answer;
    });
    record.proxy = Reflect.construct(fn,args);
    objects.push(record);
    return record.proxy;
  }});
  watch(R.Array,"fromAsync",(fn,self,args) => {
    const i = replies.length;
    ctor ??= self;
    assert.equal(self,ctor,path);
    assert.equal(args.length,1,path);
    assert.equal(Array.isArray(args[0]),i === 0,path);
    const wrapper = new Proxy(self,{construct(make,a) {
      assert.deepEqual([...a],i === 0 ? [] : [2],path);
      traces.push(["construct MyArray"]);
      const proxy = Reflect.construct(make,a);
      assert.equal(proxy,objects.at(-1).proxy,path);
      return proxy;
    }});
    const result = promise(Reflect.apply(fn,wrapper,args));
    replies.push(result);
    return result;
  });
  watch(ctx.assert,"compareArray",(fn,self,args) => {
    log ??= args[1];
    assert.equal(args[1],log,path);
    assert.deepEqual([...log],expected,path);
    assert.deepEqual([...args[0]],expected,path);
    assert.deepEqual(traces[checks++],expected,path);
    return Reflect.apply(fn,self,args);
  });
  watch(R.Array.prototype,"splice",(fn,self,args) => {
    assert.equal(self,log,path);
    assert.deepEqual([...args],[0],path);
    assert.equal(checks,1,path);
    const removed = Reflect.apply(fn,self,args);
    assert.deepEqual([...removed],expected,path);
    assert.equal(self.length,0,path);
    resets++;
    return removed;
  });
  watch(ctx,"$DONE",(fn,self,args) => {
    assert.equal(args.length,0,path);
    reports++;
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([checks,resets,reports,replies.length,objects.length,traces.length],[2,1,1,2,2,2],path);
    assert.notEqual(objects[0].proxy,objects[1].proxy,path);
    for (const [i,{object,proxy}] of objects.entries()) {
      assert.ok(types.isProxy(proxy),path);
      assert.equal(value(replies[i]),proxy,path);
      assert.deepEqual(Reflect.ownKeys(object),["0","1","length"],path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(object,"length"),
        {value:2,writable:true,enumerable:true,configurable:true},path);
      assert.deepEqual(traces[i],expected,path);
    }
  };
}
