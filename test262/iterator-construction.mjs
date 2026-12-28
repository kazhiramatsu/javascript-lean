import assert from "node:assert/strict";
import { inspectAsync } from "./iterator-inspection.mjs";
import { fromAsyncRoot as root, pinnedAsync } from "./iterator-async-metadata.mjs";

const plans = new Map([
  ["does-not-close-exhausted-async-iterator.js",{sha256:"52a07c7b31824736b5352d7cd388fce6745b4d7647c609968a3751e8472eb287",
    kind:"async",calls:1,same:1,compare:1}],
  ["does-not-close-exhausted-sync-iterator.js",{sha256:"dd32d23d5a5d9ea8c25c2ee82d61a4fc3a02cad0484845dc25bb5f0baa738cea",
    kind:"sync",calls:1,same:1,compare:1}],
  ["returned-promise-resolves-to-array.js",{sha256:"2324a60b991186d973ff5e19e2f3826ea5e26f8196ff72e7cb4076ca49f2c3b2",
    kind:"array",calls:1,same:0,compare:0}],
  ["this-constructor-with-bad-length-setter.js",{sha256:"d90d752dce53967eab09730cd6316aca609b510c21f35252d5faad2cf944dfc6",
    kind:"setter",calls:2,same:0,compare:0}],
  ["this-constructor-with-readonly-elements.js",{sha256:"eaad92fe343411e4cf6af5e8fd52575bfaf11d96d1ab960e67b307185098f619",
    kind:"overwrite",calls:2,same:10,compare:0}],
  ["this-constructor-with-readonly-length.js",{sha256:"b4c8abd86aedb2f99a779d4cb30182bc5654cc1708e4824058b2ff5ca5a1ac0c",
    kind:"length",calls:2,same:0,compare:0}],
  ["this-constructor-with-unsettable-element.js",{sha256:"dcd00619a44be6fccbaab70d19be90dcbad462ba0310865a1161fba515a58a66",
    kind:"index",calls:1,same:0,compare:0}],
  ["this-constructor.js",{sha256:"0fab95719e6c37e8278be80b78b4fa9cc1a1fbbea79aaa2ac011a18b0a3a23bf",
    kind:"constructor",calls:2,same:8,compare:2}],
  ["this-non-constructor.js",{sha256:"559a29e481802c508fd3829bbff801562ff04150837edeb51ea44287be5beecc",
    kind:"fallback",calls:2,same:0,compare:2}],
]);
function lookup(path) {
  if (path.startsWith(root)) return plans.get(path.slice(root.length));
}
export function constructionProfile(path) {
  const spec = lookup(path);
  if (spec) return ["constructor","fallback"].includes(spec.kind)
    ? "asyncIteratorConstructValues" : "asyncIteratorConstruct";
}
export function constructionMetadata(row,profile,source) {
  const spec = lookup(row.path);
  assert.ok(spec && constructionProfile(row.path) === profile,row.path);
  pinnedAsync(row,source,spec.sha256,profile === "asyncIteratorConstructValues"
    ? ["compareArray.js","asyncHelpers.js"] : ["asyncHelpers.js"]);
}

// The second run observes even the partially initialized objects that a
// rejected fromAsync call never returns. Construct the original class with
// its original newTarget. No proxy is installed on the instance itself.
export function monitorConstruction(ctx,path) {
  const spec = lookup(path);
  assert.ok(spec,path);
  const {kind} = spec;
  const {R,watch,promise,value} = inspectAsync(ctx,path);
  const exhausted = kind === "sync" || kind === "async";
  const custom = !exhausted && kind !== "array" && kind !== "fallback";
  const failing = ["setter","length","index"].includes(kind);
  const small = kind === "constructor" || kind === "fallback";
  const requests = [], checked = [], steps = [], instances = [], comparisons = [], writes = [];
  let returns = 0, reports = 0, same = 0, receiver;
  function data(object,key,expected,writable=true,configurable=true,enumerable=true) {
    assert.deepEqual({...Object.getOwnPropertyDescriptor(object,key)},
      {value:expected,writable,configurable,enumerable},path);
  }
  function instrument(input) {
    const key = kind === "sync" ? Symbol.iterator : Symbol.asyncIterator;
    let started = false;
    watch(input,key,(fn,self,args) => {
      assert.equal(self,input,path);
      assert.equal(args.length,0,path);
      assert.equal(started,false,path);
      started = true;
      const iterator = Reflect.apply(fn,self,args);
      assert.equal(iterator,input,path);
      return iterator;
    });
    watch(input,"next",(fn,self,args) => {
      assert.equal(self,input,path);
      assert.ok(started,path);
      assert.equal(args.length,0,path);
      const result = Reflect.apply(fn,self,args);
      steps.push(kind === "sync" ? result : promise(result));
      return result;
    });
    watch(input,"return",(fn,self,args) => {
      returns++;
      return Reflect.apply(fn,self,args);
    });
  }
  function construct(ctor,args,newTarget) {
    assert.notEqual(ctor,newTarget,path);
    assert.deepEqual([...args],instances.length ? [small ? 2 : 3] : [],path);
    const result = Reflect.construct(ctor,args,ctor);
    assert.equal(Object.getPrototypeOf(result),ctor.prototype,path);
    if (kind === "length") data(result,"length",99,false);
    if (kind === "index") data(result,"0",0,true,false);
    if (kind === "overwrite") {
      data(result,"length",4);
      for (let i=0;i<4;i++) data(result,i,99,false);
    }
    instances.push(result);
    return result;
  }
  watch(R.Array,"fromAsync",(fn,self,args) => {
    assert.equal(args.length,1,path);
    if (requests.length) assert.equal(self,receiver,path);
    receiver = self;
    if (exhausted) instrument(args[0]);
    else {
      assert.equal(Array.isArray(args[0]),requests.length === 0,path);
      assert.equal(args[0].length,small ? 2 : 3,path);
    }
    if (custom) {
      assert.equal(typeof self,"function",path);
      if (kind === "setter" && !requests.length) {
        const desc = Object.getOwnPropertyDescriptor(self.prototype,"length");
        assert.equal(desc.get,undefined,path);
        Object.defineProperty(self.prototype,"length",{...desc,set:new Proxy(desc.set,{
          apply(setter,target,values) {
            writes.push([target,...values]);
            return Reflect.apply(setter,target,values);
          }
        })});
      }
      self = new Proxy(self,{construct});
    } else if (kind === "fallback") {
      assert.equal(typeof self,"object",path);
      assert.equal(self.length,4000,path);
    } else assert.equal(self,R.Array,path);
    const p = promise(Reflect.apply(fn,self,args));
    requests.push(p);
    return p;
  });
  watch(ctx.assert,"throwsAsync",(fn,self,args) => {
    assert.equal(args[0],kind === "setter" ? R.Test262Error : R.TypeError,path);
    const p = promise(Reflect.apply(fn,self,args));
    checked.push(p);
    return p;
  });
  watch(ctx.assert,"sameValue",(fn,self,args) => {
    if (exhausted) assert.deepEqual([...args].slice(0,2),[false,false],path);
    same++;
    return Reflect.apply(fn,self,args);
  });
  watch(ctx.assert,"compareArray",(fn,self,args) => {
    comparisons.push(args[0]);
    return Reflect.apply(fn,self,args);
  });
  watch(ctx,"$DONE",(fn,self,args) => {
    assert.equal(args.length,0,path);
    reports++;
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(reports,1,path);
    assert.equal(requests.length,spec.calls,path);
    assert.equal(new Set(requests).size,spec.calls,path);
    assert.equal(instances.length,custom ? spec.calls : 0,path);
    assert.equal(new Set(instances).size,instances.length,path);
    assert.equal(checked.length,failing ? spec.calls : 0,path);
    assert.equal(writes.length,kind === "setter" ? spec.calls : 0,path);
    assert.equal(same,spec.same,path);
    assert.equal(comparisons.length,spec.compare,path);
    assert.equal(returns,0,path);
    assert.equal(steps.length,exhausted ? 3 : 0,path);
    for (const [i,step] of steps.entries()) {
      const item = kind === "sync" ? step : value(step);
      assert.deepEqual({...item},{value:i < 2 ? i : undefined,done:i === 2},path);
    }
    for (const [i,p] of requests.entries()) {
      const answer = value(p,failing ? "rejected" : "fulfilled");
      if (failing) {
        assert.equal(value(checked[i]),undefined,path);
        const error = kind === "setter" ? R.Test262Error : R.TypeError;
        assert.equal(answer.constructor,error,path);
        assert.equal(Object.getPrototypeOf(answer),error.prototype,path);
      }
      const dst = custom ? instances[i] : answer;
      if (custom && !failing) assert.equal(answer,dst,path);
      if (!custom) {
        assert.ok(Array.isArray(dst),path);
        assert.equal(Object.getPrototypeOf(dst),R.Array.prototype,path);
      }
      if (kind === "index") {
        data(dst,"0",0,true,false);
        assert.deepEqual(Object.keys(dst),["0"],path);
        continue;
      }
      const n = small || exhausted ? 2 : 3;
      for (let j=0;j<n;j++) data(dst,j,small ? j+1 : j);
      if (kind === "setter") {
        assert.equal(writes[i][0],dst,path);
        assert.deepEqual(writes[i].slice(1),[n],path);
        assert.equal(Object.hasOwn(dst,"length"),false,path);
      } else if (kind === "length") data(dst,"length",99,false);
      else data(dst,"length",n,true,custom,custom);
      if (kind === "overwrite") data(dst,"3",99,false);
      if (kind === "constructor") assert.deepEqual([...comparisons[i]],i ? [n] : [],path);
      if (kind === "fallback" || exhausted) assert.equal(comparisons[i],answer,path);
    }
  };
}
