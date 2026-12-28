import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { types } from "node:util";
import { Script } from "node:vm";

const root = "test/built-ins/Array/fromAsync/";
const plans = new Map([
  ["mapfn-throws-close-async-iterator-awaited.js",{sha256:"21616b3fafcdeeb071f7246e895485bfb32b1fde8162326eb5c644095c292304",
    wait:true,errors:["Test262Error"],mapper:"sync",input:"async"}],
  ["async-iterable-input-iteration-err.js",{sha256:"5b452e3c001f603815c5722b599e8bbf0c476bd736147df5f79dc1ab63fa45f8",
    errors:["Test262Error"]}],
  ["asyncitems-arraylike-length-accessor-throws.js",{sha256:"d59e280efbac8026d2c3b645deba2f41fd5891082d216f8640248f73da064260",
    errors:["Test262Error","TypeError"]}],
  ["asyncitems-arraylike-too-long.js",{sha256:"80fb021cac7c38dda6daf70178238ed60b46e1c85a136fa3b316909e7367eda4",
    errors:["RangeError"],borrowed:true}],
  ["asyncitems-asynciterator-not-callable.js",{sha256:"c94b68b0ab2503cb332b9a1cac03da7fdc6245f383803f34bb44901c2c697931",
    errors:["TypeError","TypeError","TypeError","TypeError","TypeError","TypeError"],key:"asyncIterator"}],
  ["asyncitems-asynciterator-throws.js",{sha256:"6024a125f3649b5292d880e6bdb32930b7d7ea7381728845019b6bbc6c87cead",
    errors:["Test262Error"]}],
  ["asyncitems-iterator-not-callable.js",{sha256:"28eba6de702e134c527570eacf3e23663c3c66ca37f8f38bc71b23bc8383468c",
    errors:["TypeError","TypeError","TypeError","TypeError","TypeError","TypeError"],key:"iterator"}],
  ["asyncitems-iterator-throws.js",{sha256:"1afa124b4708148ead7904c62fb9698e71c48fc61428e84abc7f61386a6dfdae",
    errors:["Test262Error"]}],
  ["asyncitems-null-undefined.js",{sha256:"139e09a7a534000fd6fd42bbe2805f09f177f8f3c69fef802ac4d59a70778d34",
    errors:["TypeError","TypeError"],nullish:true}],
  ["mapfn-not-callable.js",{sha256:"99c74e5b02ed5636714f70c68c1ee8b09901b8bdaa74574d89373a28f7575f8f",
    errors:["TypeError","TypeError","TypeError","TypeError","TypeError","TypeError","TypeError"],badMapper:true}],
  ["non-iterable-input-element-access-err.js",{sha256:"ffdfbdc03275aef982ede66c03be154136a4231468a6f8e616a0ac3847f8aeea",
    errors:["Test262Error"],unawaited:true}],
  ["sync-iterable-iteration-err.js",{sha256:"49d9d52bdef54bc5e6e16411c5a75bc2751b8e0f7586636ec25cbd33a75e736a",
    errors:["Test262Error"]}],
  ["mapfn-async-throws-close-async-iterator.js",{sha256:"6ccd9527ea70408a572925e3528a97daa8ce852e264e102b64e243131850d933",
    close:true,errors:["Error"],mapper:"async",input:"async",compare:true}],
  ["mapfn-async-throws-close-sync-iterator.js",{sha256:"345e1e64442b59c19864b6dfbf7b564f859b8a77c2075cac7b7770b4c71f8d05",
    close:true,errors:["Error"],mapper:"async",input:"sync",compare:true}],
  ["mapfn-async-throws.js",{sha256:"1a4c858018031df2eaef84e616adc4beebdc95d9b1b018aa67302660e5e2b178",
    close:true,errors:["Test262Error"],mapper:"async"}],
  ["mapfn-sync-throws-close-async-iterator.js",{sha256:"aea884543e430ae545fb6a7d49fdfd7e9ed7b1a43ff520819e182afe61e85e1a",
    close:true,errors:["Error"],mapper:"sync",input:"async",compare:true}],
  ["mapfn-sync-throws-close-sync-iterator.js",{sha256:"4f7b4589d98bdd03fb2af14a6e144b2ea78ef2342bb70017d70c2d7648518ae1",
    close:true,errors:["Error"],mapper:"sync",input:"sync",compare:true}],
  ["mapfn-sync-throws.js",{sha256:"a2d28bc86b1c9087bb2cb8f802ba4577c98652217ad2cf8911f5bfc4cf7508ca",
    close:true,errors:["Test262Error"],mapper:"sync"}],
  ["mapfn-throws-close-rejection-not-masked.js",{sha256:"5f1279fe5b8ad5a4918ffc92f0a5b4b987f84fb70a34b748d9b44450b253f438",
    close:true,errors:["Test262Error"],mapper:"sync",input:"async",mask:true}],
  ["sync-iterable-with-thenable-async-mapped-callback-err.js",{sha256:"c593fb9d4568a7e9d15c71eab66e8bfeeb76d7c8220c466aedbeb3fa33b1f095",
    close:true,errors:["Test262Error"],mapper:"async",mappedValue:0}],
  ["sync-iterable-with-thenable-sync-mapped-callback-err.js",{sha256:"23005e2fec4e8535586e49f604f362ba9a07e48c4a914460b40aa1283350221f",
    close:true,errors:["Test262Error"],mapper:"sync",mappedValue:0}],
  ["this-constructor-with-unsettable-element-closes-async-iterator.js",{sha256:"acaac15c963d79f198d64f9f05d17fd3a16225f43f0f3a0e81c5e2d1921d4aa7",
    close:true,errors:["TypeError"],input:"async",define:true}],
  ["this-constructor-with-unsettable-element-closes-sync-iterator.js",{sha256:"b962a6340cee4c44bca4e59df30781817f0ff387bd32fc925fe4a9033ca27cfc",
    close:true,errors:["TypeError"],input:"sync",define:true}],
]);

function lookup(path) {
  if (path.startsWith(root)) return plans.get(path.slice(root.length));
}

export function rejectProfile(path) {
  const plan = lookup(path);
  if (plan?.wait) return "asyncIteratorWait";
  if (plan) return plan.close ? "asyncIteratorClose" : "asyncIteratorReject";
}

export function rejectMetadata(row,profile,source) {
  const path = row.path;
  assert.ok(profile && rejectProfile(path) === profile,path);
  const plan = lookup(path);
  const features = plan.badMapper ? ["Array.fromAsync","BigInt","Symbol"] : ["Array.fromAsync"];
  assert.equal(row.sha256,plan.sha256,path);
  if (source !== undefined) {
    assert.equal(typeof source,"string",path);
    assert.equal(createHash("sha256").update(source).digest("hex"),plan.sha256,path);
  }
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,["async"],["sloppy","strict"],features,["asyncHelpers.js"],
      ["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"]],path);
}

const timeout = {timeout:1000};
const realm = new Script(`({
  Array, Object, Error, TypeError, Test262Error, RangeError,
  promise:Promise.prototype,
  observe(job,notify) { Promise.prototype.then.call(job,
    value => notify("fulfilled",value),reason => notify("rejected",reason)) }
})`);
const checkpoint = new Script("void 0");

// A second, instrumented realm observes the original methods. The first
// run has no extra reactions and still detects any unhandled rejection.
export function monitorReject(ctx,path) {
  const spec = lookup(path);
  assert.ok(spec,path);
  const R = realm.runInContext(ctx,timeout);
  const events = [], calls = [], checks = [], actions = [];
  let reason, mapperPromise, step, returned, output;
  let same = 0, flags = 0;
  const promise = job => {
    assert.ok(types.isPromise(job) && Object.getPrototypeOf(job) === R.promise,path);
    return job;
  };
  const observe = (object,key,apply) => {
    object[key] = new Proxy(object[key],{apply});
  };

  function watchIterator(input) {
    const key = spec.input === "async" ? Symbol.asyncIterator : Symbol.iterator;
    for (const [name,event] of [[key,"open"],["next","step"],["return","close"]]) {
      observe(input,name,(fn,receiver,args) => {
        assert.equal(receiver,input,path);
        assert.equal(args.length,0,path);
        events.push(event);
        const value = Reflect.apply(fn,receiver,args);
        if (event === "open") assert.equal(value,input,path);
        else if (event === "step") step = value;
        else {
          returned = value;
          if (spec.wait) R.observe(promise(returned),state => events.push("return:"+state));
        }
        return value;
      });
    }
  }
  if (spec.define) observe(R.Object,"defineProperty",(fn,receiver,args) => {
    const value = Reflect.apply(fn,receiver,args);
    if (args[1] === 0) {
      assert.equal(output,undefined,path);
      output = args[0];
      events.push("define");
    }
    return value;
  });
  observe(R.Array,"fromAsync",(fn,receiver,args) => {
    const [input,map] = args, index = calls.length;
    assert.ok(index < spec.errors.length,path);
    assert.equal(args.length,spec.mapper || spec.badMapper ? 2 : 1,path);
    if (spec.borrowed) assert.equal(Object.getPrototypeOf(receiver),R.Object.prototype,path);
    else if (spec.define) assert.equal(receiver.name,"MyArray",path);
    else assert.equal(receiver,R.Array,path);
    if (spec.nullish) assert.equal(input,[null,undefined][index],path);
    if (spec.key) assert.equal(typeof input[Symbol[spec.key]],
      ["boolean","string","symbol","number","bigint","object"][index],path);
    if (spec.badMapper) assert.equal(map === null ? "null" : typeof map,
      ["null","object","string","boolean","number","bigint","symbol"][index],path);
    if (spec.input) watchIterator(input);
    if (spec.mapper) args[1] = new Proxy(map,{
      apply(target,self,parameters) {
        events.push("map");
        assert.equal(self,undefined,path);
        assert.deepEqual([...parameters],[spec.mappedValue ?? 1,0],path);
        try {
          const value = Reflect.apply(target,self,parameters);
          assert.equal(spec.mapper,"async",path);
          mapperPromise = promise(value);
          return value;
        } catch (error) {
          assert.equal(spec.mapper,"sync",path);
          reason = error;
          throw error;
        }
      }
    });
    const job = promise(Reflect.apply(fn,receiver,args));
    calls.push(job);
    if (spec.wait) R.observe(job,state => events.push("result:"+state));
    return job;
  });
  observe(ctx.assert,"throwsAsync",(fn,receiver,[expected,action,...tail]) => {
    const index = checks.length;
    assert.ok(index < spec.errors.length,path);
    assert.equal(expected,R[spec.errors[index]],path);
    const probe = new Proxy(action,{
      apply(f,self,args) {
        assert.equal(args.length,0,path);
        const value = promise(Reflect.apply(f,self,args));
        actions.push(value);
        assert.equal(value,calls[index],path);
        return value;
      }
    });
    const checked = promise(Reflect.apply(fn,receiver,[expected,probe,...tail]));
    checks.push(checked);
    R.observe(checked,(state,value) => events.push([index,state,value]));
    return checked;
  });
  observe(ctx.assert,"sameValue",(fn,self,args) => {
    const pair = [...args].slice(0,2);
    if (spec.wait) events.push(pair);
    else assert.deepEqual(pair,[1,1],path);
    same++;
    return Reflect.apply(fn,self,args);
  });
  observe(ctx,"assert",(fn,self,args) => {
    flags++;
    assert.equal(args[0],true,path);
    events.push("flag");
    return Reflect.apply(fn,self,args);
  });
  observe(ctx,"$DONE",(fn,self,args) => {
    assert.equal(args.length,0,path);
    events.push("done");
    return Reflect.apply(fn,self,args);
  });

  // Read native promise states only after the original callbacks finish.
  function settlement(job,outcome) {
    const replies = [];
    R.observe(promise(job),(state,value) => replies.push({state,value}));
    checkpoint.runInContext(ctx,timeout);
    assert.equal(replies.length,1,path);
    assert.equal(replies[0].state,outcome,path);
    return replies[0].value;
  }
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(calls.length,spec.errors.length,path);
    assert.equal(new Set(calls).size,calls.length,path);
    assert.equal(actions.length,calls.length,path);
    assert.equal(checks.length,calls.length,path);
    assert.equal(same,spec.wait ? 2 : spec.compare ? 1 : 0,path);
    assert.equal(flags,spec.input ? 1 : 0,path);
    const expected = [];
    if (spec.input) expected.push("open");
    if (spec.define) expected.push("define");
    if (spec.input) expected.push("step");
    if (spec.mapper) expected.push("map");
    if (spec.input) expected.push("close");
    if (spec.wait) expected.push(["function","function"],[false,false],
      "return:fulfilled","result:rejected");
    if (spec.unawaited) expected.push("done");
    for (const [i,ctor] of spec.errors.entries()) {
      expected.push([i,"fulfilled",undefined]);
      const error = settlement(calls[i],"rejected");
      assert.equal(error.constructor,R[ctor],path);
      assert.equal(Object.getPrototypeOf(error),R[ctor].prototype,path);
      if (spec.mapper) {
        const thrown = spec.mapper === "async" ? settlement(mapperPromise,"rejected") : reason;
        assert.equal(error,thrown,path);
      }
    }
    if (spec.input) {
      expected.push("flag");
      const result = spec.input === "async" ? settlement(step,"fulfilled") : step;
      assert.deepEqual({...result},{value:1,done:false},path);
      if (spec.mask) {
        const later = settlement(returned,"rejected");
        assert.equal(later.constructor,R.Error,path);
        assert.equal(later.message,"return rejects",path);
        assert.notEqual(later,reason,path);
      } else {
        const closed = spec.input === "async" ? settlement(returned,"fulfilled") : returned;
        assert.deepEqual({...closed},spec.wait ? {} : {done:true},path);
      }
    }
    if (spec.define) assert.deepEqual(Object.getOwnPropertyDescriptor(output,0),
      {value:0,writable:true,enumerable:true,configurable:false},path);
    if (!spec.unawaited) expected.push("done");
    assert.deepEqual(events,expected,path);
  };
}
