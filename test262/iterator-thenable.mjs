import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { types } from "node:util";
import { Script } from "node:vm";

const root = "test/built-ins/Array/fromAsync/";
const plans = new Map([
  ["non-iterable-input-with-thenable-async-mapped-callback-err.js",{sha256:"3a01500e2104594dd78882eb1c930000dc36f4333cc705a3d71be952280828b0",
    then:"resolve",map:"async",throws:true,early:true}],
  ["non-iterable-input-with-thenable-element-rejects.js",{sha256:"6325421bbbbc6359b5dd095cbd0b08a23bc91f0dc04c16a8830993d34edd7afb",
    then:"reject"}],
  ["non-iterable-input-with-thenable-sync-mapped-callback-err.js",{sha256:"0e6bb5930b89d7964f1aaea16624a22fd714df5587e9cc4078ea82f1a69a6024",
    then:"scalar",map:"sync",throws:true,early:true}],
  ["non-iterable-sync-mapped-callback-err.js",{sha256:"e7bf2d4e479fbd599a324f5b1884ff0225fd72fbd31e3c20716935daff4600c4",
    then:"resolve",map:"sync",throws:true}],
  ["non-iterable-with-thenable-async-mapped-awaits-once.js",{sha256:"1b3e0d4afc9d6111b97ff8ad6b1c8bed546342c2cb596225c22a368af5c8f22e",
    then:"resolve",map:"async",count:true}],
  ["non-iterable-with-thenable-awaits-once.js",{sha256:"8120a82319a2dd52a0098e51e6af98e96c8111deb14a396413bedfe1641d6689",
    then:"resolve",count:true}],
  ["non-iterable-with-thenable-sync-mapped-awaits-once.js",{sha256:"60b29293fd3ba6c33cc8965b87bd00232de06f1ae6770a074028b0988c73aef6",
    then:"resolve",map:"sync",count:true}],
  ["non-iterable-with-thenable-then-method-err.js",{sha256:"2f4fd9f443368edbac1e49b3009a603a58ae8f3aff0757f776ab3542996f1e71",
    then:"throw",early:true}],
  ["sync-iterable-with-rejecting-thenable-rejects.js",{sha256:"4f15d222ae50bee025b8097fc89373a21be2d1861b1ea00df1910e49b277bd68",
    cursor:true,then:"reject"}],
  ["sync-iterable-with-thenable-async-mapped-awaits-once.js",{sha256:"ed4fd234d2942194260b866217fe661698b3c3aafad40765b342ad835ab8b209",
    cursor:true,then:"resolve",map:"async",count:true}],
  ["sync-iterable-with-thenable-awaits-once.js",{sha256:"dcc98f2daa45c9f12908d18a5886e53ca8be50e044bc17b7e11c7f5159252e11",
    cursor:true,then:"resolve",count:true}],
  ["sync-iterable-with-thenable-sync-mapped-awaits-once.js",{sha256:"4d95da37612468ca9681434117dd6f9619afff091f35c2ebcb4afbb22d83b772",
    cursor:true,then:"resolve",map:"sync",count:true}],
  ["sync-iterable-with-thenable-then-method-err.js",{sha256:"64dc3209d59ecc7051396372e5685106d290a5e354deade68a909ab0ce7e2913",
    cursor:true,then:"throw"}],
  ["non-iterable-with-non-promise-thenable.js",{sha256:"66b2f1518b96fc17fe0110d8885aa761fa424f95cb77e597e714de1996c92b43",
    then:"resolve",values:true}],
  ["sync-iterable-input-with-non-promise-thenable.js",{sha256:"5d0cc743fbf0745ef648582c4f0c738c501faa88c6b8fbb95c74c0d149a3995b",
    cursor:true,then:"resolve",values:true}],
  ["sync-iterable-with-rejecting-thenable-closes.js",{sha256:"74a69c991c2f2137806226c1b7071d0d1eaed4cb75f68e91a48293f3a4bde310",
    generator:true,then:"empty"}],
]);
function lookup(path) {
  if (path.startsWith(root)) return plans.get(path.slice(root.length));
}
export function thenableProfile(path) {
  const p = lookup(path);
  if (p) return p.generator ? "asyncIteratorFinally" :
    p.values ? "asyncIteratorThenableValues" : "asyncIteratorThenable";
}

export function thenableMetadata(row,profile,source) {
  const path = row.path, spec = lookup(path);
  assert.ok(spec && thenableProfile(path) === profile,path);
  const includes = spec.values ? ["compareArray.js","asyncHelpers.js"] : ["asyncHelpers.js"];
  assert.equal(row.sha256,spec.sha256,path);
  if (source !== undefined) {
    assert.equal(typeof source,"string",path);
    assert.equal(createHash("sha256").update(source).digest("hex"),spec.sha256,path);
  }
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,["async"],["sloppy","strict"],["Array.fromAsync"],includes,
      ["assert.js","sta.js","doneprintHandle.js",...includes]],path);
}

const timeout = {timeout:1000};
const realm = new Script(`({
  Array, Object, Test262Error, promise:Promise.prototype,
  observe(p,notify) { Promise.prototype.then.call(p,
    x => notify("fulfilled",x),e => notify("rejected",e)) }
})`);
const checkpoint = new Script("void 0");

// The instrumented replay does not construct a replacement iterator,
// thenable or promise. It records calls through the supplied methods.
export function monitorThenable(ctx,path) {
  const spec = lookup(path);
  assert.ok(spec,path);
  const R = realm.runInContext(ctx,timeout);
  const rejected = !spec.count && !spec.values;
  const checks = [], events = [], done = [];
  let request, input, body, checked, fallback, scalar, mapped, thrown, output;
  let assimilations = 0, next = 0, returns = 0, callbacks = 0, comparisons = 0;
  const promise = p => {
    assert.ok(types.isPromise(p) && Object.getPrototypeOf(p) === R.promise,path);
    return p;
  };
  const watch = (o,key,apply) => { o[key] = new Proxy(o[key],{apply}); };
  function instrument(element) {
    if (spec.then === "scalar") {
      assert.equal(element,0,path);
      scalar = element;
      return;
    }
    assert.equal(Object.getPrototypeOf(element),R.Object.prototype,path);
    watch(element,"then",(fn,self,args) => {
      assert.equal(self,element,path);
      assert.equal(++assimilations,1,path);
      assert.equal(args.length,2,path);
      assert.ok(args.every(x => typeof x === "function"),path);
      assert.notEqual(args[0],args[1],path);
      // A thenable is called by a Promise job after fromAsync has returned.
      promise(request);
      events.push("then");
      const setters = args.map((f,i) => new Proxy(f,{
        apply(target,receiver,values) {
          assert.equal(i,spec.then === "resolve" ? 0 : 1,path);
          assert.equal(values.length,spec.then === "empty" ? 0 : 1,path);
          checks.push(i);
          if (i === 0) scalar = values[0];
          else thrown = values[0];
          return Reflect.apply(target,receiver,values);
        }
      }));
      try { return Reflect.apply(fn,self,setters); }
      catch (error) {
        assert.equal(spec.then,"throw",path);
        thrown = error;
        throw error;
      }
    });
  }
  watch(ctx,"asyncTest",(fn,self,[action]) => {
    const observed = new Proxy(action,{
      apply(target,receiver,args) {
        assert.equal(body,undefined,path);
        body = promise(Reflect.apply(target,receiver,args));
        return body;
      }
    });
    return Reflect.apply(fn,self,[observed]);
  });
  watch(R.Array,"fromAsync",(fn,self,args) => {
    assert.equal(request,undefined,path);
    assert.equal(self,R.Array,path);
    assert.equal(args.length,spec.map ? 2 : 1,path);
    input = args[0];
    if (spec.cursor || spec.generator) {
      watch(input,"next",(target,receiver,values) => {
        assert.equal(receiver,input,path);
        const step = Reflect.apply(target,receiver,values);
        next++;
        assert.equal(step.done,next === 2,path);
        if (next === 1) instrument(step.value);
        return step;
      });
      if (spec.generator) watch(input,"return",(target,receiver,values) => {
        assert.equal(receiver,input,path);
        assert.equal(values.length,0,path);
        returns++;
        const result = Reflect.apply(target,receiver,values);
        assert.deepEqual({...result},{done:true,value:undefined},path);
        events.push("close");
        return result;
      });
    } else {
      assert.equal(input.length,1,path);
      instrument(input[0]);
    }
    if (spec.map) args[1] = new Proxy(args[1],{
      apply(target,receiver,values) {
        assert.equal(++callbacks,1,path);
        assert.equal(receiver,undefined,path);
        assert.equal(values.length,2,path);
        assert.equal(values[0],scalar,path);
        assert.equal(values[1],0,path);
        try {
          mapped = Reflect.apply(target,receiver,values);
          if (spec.map === "async") promise(mapped);
          return mapped;
        } catch (e) {
          assert.equal(spec.map,"sync",path);
          thrown = e;
          throw e;
        }
      }
    });
    request = promise(Reflect.apply(fn,self,args));
    return request;
  });
  watch(ctx.assert,"throwsAsync",(fn,self,[ctor,action]) => {
    assert.equal(checked,undefined,path);
    assert.equal(ctor,R.Test262Error,path);
    const observed = new Proxy(action,{
      apply(target,receiver,args) {
        fallback = Reflect.apply(target,receiver,args);
        assert.equal(fallback,request,path);
        return fallback;
      }
    });
    checked = promise(Reflect.apply(fn,self,[ctor,observed]));
    R.observe(checked,state => events.push(state));
    return checked;
  });
  watch(ctx.assert,"sameValue",(fn,self,args) => {
    assert.deepEqual([...args],[1,1],path);
    comparisons++;
    return Reflect.apply(fn,self,args);
  });
  if (spec.values) watch(ctx.assert,"compareArray",(fn,self,args) => {
    comparisons++;
    output = args[0];
    assert.notEqual(output,args[1],path);
    assert.equal(output[0],scalar,path);
    assert.equal(args[1][0],scalar,path);
    return Reflect.apply(fn,self,args);
  });
  watch(ctx,"$DONE",(fn,self,args) => {
    done.push([...args]);
    events.push("done");
    return Reflect.apply(fn,self,args);
  });
  function value(p,expected) {
    const rows = [];
    R.observe(promise(p),(state,v) => rows.push({state,v}));
    checkpoint.runInContext(ctx,timeout);
    assert.equal(rows.length,1,path);
    assert.equal(rows[0].state,expected,path);
    return rows[0].v;
  }
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual(done,spec.generator ? [[undefined]] : [[]],path);
    const state = rejected ? "rejected" : "fulfilled";
    const result = value(request,state);
    assert.equal(value(body,spec.generator ? "rejected" : "fulfilled"),undefined,path);
    assert.equal(next,spec.generator ? 1 : spec.cursor ? rejected ? 1 : 2 : 0,path);
    // A separate observation of the pinned host. The Test262 assertion
    // only counts executions of finally. Node calls return once more on
    // the completed generator, with no second execution of its cleanup.
    assert.equal(returns,spec.generator ? 2 : 0,path);
    assert.equal(callbacks,spec.map ? 1 : 0,path);
    assert.equal(assimilations,spec.then === "scalar" ? 0 : 1,path);
    assert.deepEqual(checks,spec.then === "resolve" ? [0] :
      spec.then === "reject" || spec.then === "empty" ? [1] : [],path);
    assert.equal(comparisons,spec.count || spec.values || spec.generator ? 1 : 0,path);
    if (spec.map === "async") {
      const reply = value(mapped,state);
      if (spec.throws) thrown = reply;
      else assert.equal(reply,scalar,path);
    } else if (spec.map && !spec.throws) assert.equal(mapped,scalar,path);
    if (spec.generator) {
      assert.equal(result,undefined,path);
      assert.equal(checked,undefined,path);
      assert.deepEqual(events,["then","close","close","done"],path);
    } else if (rejected) {
      assert.equal(fallback,request,path);
      assert.equal(value(checked,"fulfilled"),undefined,path);
      assert.equal(result,thrown,path);
      assert.equal(result.constructor,R.Test262Error,path);
      assert.equal(Object.getPrototypeOf(result),R.Test262Error.prototype,path);
      assert.deepEqual(events.filter(x=>x !== "then"),
        spec.early ? ["done","fulfilled"] : ["fulfilled","done"],path);
    } else {
      assert.deepEqual(events,["then","done"],path);
      assert.equal(checked,undefined,path);
      assert.equal(Object.getPrototypeOf(scalar),R.Object.prototype,path);
      assert.equal(Object.getPrototypeOf(result),R.Array.prototype,path);
      assert.equal(result.length,1,path);
      assert.equal(result[0],scalar,path);
      assert.ok(Object.hasOwn(result,"0"),path);
      if (spec.values) assert.equal(result,output,path);
    }
  };
}
