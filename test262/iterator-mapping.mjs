import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { fromAsyncRoot as root, pinnedAsync } from "./iterator-async-metadata.mjs";

const plans = new Map([
  ["mapfn-async-arraylike.js",{sha256:"e2de5551e17ada1b3a76bada6f7e87063d0094cabe09a6c34c9e8f9afbf7613c",
    route:"like",mapper:"promise",shape:"product"}],
  ["mapfn-async-iterable-async.js",{sha256:"7a40ba5de18464dbb0095f735f8351d2531b669845a433db8284c73fb7563cc9",
    route:"async",mapper:"promise",shape:"product"}],
  ["mapfn-async-iterable-sync.js",{sha256:"5e75e582fbbd1392291b78f5cde50d52f32000c95169093afff6f9b70b2655e5",
    route:"sync",mapper:"promise",shape:"product"}],
  ["mapfn-sync-arraylike.js",{sha256:"ed1d6720a174e0372d32184e65fb070e5e30f29c7da5f9a70b137dea63f78a48",
    route:"like",mapper:"scalar",shape:"product"}],
  ["mapfn-sync-iterable-async.js",{sha256:"41bb939430a4dc27f0b5091146695d140e520dfb21a69a433923e65dcae4a398",
    route:"async",mapper:"scalar",shape:"product"}],
  ["mapfn-sync-iterable-sync.js",{sha256:"0f3cd5568eec03c149457fce58e524cb5d099bfc5be436c6584658e8f6283913",
    route:"sync",mapper:"scalar",shape:"product"}],
  ["async-iterable-async-mapped-awaits-once.js",{sha256:"a12a2378eac892bed4f91a05635c3c2bee99105e46f1cbbe8aabec34269b8eae",
    route:"async",mapper:"thenable",shape:"count"}],
  ["non-iterable-input-with-thenable-async-mapped-awaits-callback-result-once.js",{sha256:"320418c5bf727e44cb0901713d59eec444613d462b30d3f40ba5bff5884b86fc",
    route:"like",mapper:"adopt",shape:"count"}],
  ["async-iterable-input-does-not-await-input.js",{sha256:"f5e8c6fd5fe95359b5e203b49d81bd3d5180a874186b1bfa1b12f030b27ca78d",
    route:"async",shape:"identity"}],
  ["async-iterable-input.js",{sha256:"084d55a23840a3d07c6d4e555ca06ecdeec97421d743822774d678295d942d4b",
    route:"async",shape:"delegate"}],
]);

function lookup(path) {
  if (path.startsWith(root)) return plans.get(path.slice(root.length));
}

export function mappingProfile(path) {
  const spec = lookup(path);
  if (spec) return spec.shape === "product" ? "asyncIteratorMap" :
    spec.shape === "count" ? "asyncIteratorMapCounter" : "asyncIteratorMapValues";
}

export function mappingMetadata(row,profile,source) {
  const spec = lookup(row.path);
  assert.ok(spec && mappingProfile(row.path) === profile,row.path);
  const includes = spec.shape === "product" ? ["asyncHelpers.js","compareArray.js"] :
    spec.shape === "count" ? ["asyncHelpers.js"] : ["compareArray.js","asyncHelpers.js"];
  pinnedAsync(row,source,spec.sha256,includes);
}

const timeout = {timeout:1000};
const realm = new Script(`({
  Array, Object, promise:Promise.prototype,
  observe(p,notify) { Promise.prototype.then.call(p,
    x => notify("fulfilled",x),e => notify("rejected",e)) }
})`);
const checkpoint = new Script("void 0");

// Record a second execution in a fresh realm. Keep the supplied generators,
// callbacks, step results and promises. No reads past the captured length.
export function monitorMapping(ctx,path) {
  const spec = lookup(path);
  assert.ok(spec,path);
  const R = realm.runInContext(ctx,timeout);
  const product = spec.shape === "product", identity = spec.shape === "identity";
  const length = product ? 4 : identity ? 1 : 3;
  const observed = [], mapped = [], read = [], calls = [], awaited = [], order = [];
  let request, input, output, cursor, expected, comparisons = 0;
  const watch = (o,k,apply) => { o[k] = new Proxy(o[k],{apply}); };
  function promise(p) {
    assert.ok(types.isPromise(p) && Object.getPrototypeOf(p) === R.promise,path);
    return p;
  }
  function fulfilled(p) {
    const replies = [];
    R.observe(promise(p),(state,value) => replies.push({state,value}));
    checkpoint.runInContext(ctx,timeout);
    assert.equal(replies.length,1,path);
    assert.equal(replies[0].state,"fulfilled",path);
    return replies[0].value;
  }
  function installIterator() {
    const key = spec.route === "sync" ? Symbol.iterator : Symbol.asyncIterator;
    watch(input,key,(method,self,args) => {
      assert.equal(self,input,path);
      assert.equal(args.length,0,path);
      assert.equal(cursor,undefined,path);
      cursor = Reflect.apply(method,self,args);
      watch(cursor,"next",(fn,receiver,values) => {
        assert.equal(receiver,cursor,path);
        assert.equal(values.length,0,path);
        order.push("next");
        const result = Reflect.apply(fn,receiver,values);
        observed.push(spec.route === "sync" ? result : promise(result));
        return result;
      });
      return cursor;
    });
  }
  function installReads() {
    for (const key of ["length",...Object.keys(input).filter(k=>/^\d+$/.test(k))]) {
      const value = input[key];
      Object.defineProperty(input,key,{configurable:true,enumerable:true,get() {
        assert.equal(this,input,path);
        order.push("get:"+key);
        if (key !== "length") read.push(value);
        return value;
      }});
    }
  }
  watch(R.Array,"fromAsync",(fn,self,args) => {
    assert.equal(request,undefined,path);
    assert.equal(self,R.Array,path);
    assert.equal(args.length,spec.mapper ? 2 : 1,path);
    input = args[0];
    if (spec.route === "like") installReads();
    else installIterator();
    if (spec.mapper) args[1] = new Proxy(args[1],{
      apply(mapper,receiver,values) {
        const i = calls.length;
        assert.equal(receiver,undefined,path);
        assert.deepEqual([...values],[product ? 2*i : i,i],path);
        assert.ok(i < length,path);
        order.push("map");
        calls.push(values[0]);
        const result = Reflect.apply(mapper,receiver,values);
        mapped.push(result);
        if (spec.mapper === "thenable") watch(result,"then",(then,target,callbacks) => {
          assert.equal(target,result,path);
          assert.equal(callbacks.length,2,path);
          assert.ok(callbacks.every(f=>typeof f === "function"),path);
          assert.notEqual(callbacks[0],callbacks[1],path);
          order.push("then");
          awaited.push(i);
          return Reflect.apply(then,target,callbacks);
        });
        return result;
      }
    });
    request = promise(Reflect.apply(fn,self,args));
    return request;
  });
  watch(ctx.assert,"compareArray",(fn,self,args) => {
    assert.notEqual(spec.shape,"count",path);
    assert.notEqual(args[0],args[1],path);
    comparisons++;
    [output,expected] = args;
    order.push("compare");
    return Reflect.apply(fn,self,args);
  });
  watch(ctx.assert,"sameValue",(fn,self,args) => {
    assert.equal(spec.shape,"count",path);
    assert.deepEqual([...args],[length,length],path);
    comparisons++;
    order.push("count");
    return Reflect.apply(fn,self,args);
  });
  watch(ctx,"$DONE",(fn,self,args) => {
    assert.equal(args.length,0,path);
    order.push("done");
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,undefined,path);
    const result = fulfilled(request);
    assert.equal(Object.getPrototypeOf(result),R.Array.prototype,path);
    assert.equal(result.length,length,path);
    assert.equal(comparisons,1,path);
    assert.equal(calls.length,spec.mapper ? length : 0,path);
    assert.equal(mapped.length,calls.length,path);
    assert.deepEqual(awaited,spec.mapper === "thenable" ? [0,1,2] : [],path);
    const like = spec.route === "like";
    assert.equal(read.length,like ? length : 0,path);
    assert.equal(observed.length,like ? 0 : length+1,path);
    const steps = observed.map(step => spec.route === "sync" ? step : fulfilled(step));
    const sequence = like ? ["get:length"] : [];
    for (let i=0;i<length;i++) {
      sequence.push(like ? "get:"+i : "next");
      if (spec.mapper) sequence.push("map");
      if (spec.mapper === "thenable") sequence.push("then");
      if (!like) assert.equal(steps[i].done,false,path);
      const raw = like ? read[i] : steps[i].value;
      const value = like && (product ? i === 2 : i > 0) ? fulfilled(raw) : raw;
      if (identity) assert.equal(Object.getPrototypeOf(fulfilled(value)),R.Object.prototype,path);
      else assert.equal(value,product ? 2*i : i,path);
      if (spec.mapper) assert.equal(calls[i],value,path);
      const answer = product ? value*i : value;
      if (spec.mapper === "promise" || spec.mapper === "adopt")
        assert.equal(fulfilled(mapped[i]),answer,path);
      if (spec.mapper === "scalar") assert.equal(mapped[i],answer,path);
      assert.deepEqual({...Object.getOwnPropertyDescriptor(result,i)},
        {value:answer,writable:true,enumerable:true,configurable:true},path);
      assert.equal(result[i],answer,path);
      if (expected) assert.equal(expected[i],answer,path);
    }
    if (!like) {
      sequence.push("next");
      assert.equal(steps[length].done,true,path);
      assert.equal(steps[length].value,undefined,path);
    }
    if (spec.shape !== "count") {
      assert.equal(output,result,path);
      assert.equal(expected.length,length,path);
    }
    sequence.push(spec.shape === "count" ? "count" : "compare","done");
    assert.deepEqual(order,sequence,path);
  };
}
