import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";
import { types } from "node:util";

const root = "test/built-ins/Array/fromAsync/";
// These observations are independent of the proof. Keep both original
// helper orders, and authenticate every source before applying its plan.
const cases = new Map([
  ["asyncitems-array-add-to-empty.js",{sha256:"4b50abee25cd7aa57fc393960a581d6b27c9c4c709edede4d78995ff74ae7a47",
    before:[],after:[7],out:[]}],
  ["asyncitems-array-add-to-singleton.js",{sha256:"9fb088fae8afb68daf879d3cc1c340a7f6079e4010a3356610659d922ad399ed",
    before:[1],after:[1,7],out:[1,7]}],
  ["asyncitems-array-add.js",{sha256:"e4112c2b9090c3d26d7b826daad00769aeaada69a972861042af7777a7bd79f7",
    before:[1,2,3],after:[1,2,3,4],out:[1,2,3,4]}],
  ["asyncitems-array-mutate.js",{sha256:"8ff01ea754d7947bcd471c5903e68c1357d260330217a52c64e3c9ada2dc1e54",
    before:[1,2,3],after:[7,8,3],out:[1,8,3]}],
  ["asyncitems-array-remove.js",{sha256:"cce0b068200022003f1602157d5807b3f8a5dbf3bab9c366dbecf1d1dcaa829b",
    before:[1,2,3],after:[1,2],out:[1,2]}],
  ["asyncitems-arraybuffer.js",{sha256:"36f69df7ca4273a7bcf915be6c2dc8565ab2f84ce760ebb6cc395059694c9661",
    out:[]}],
  ["asyncitems-arraylike-holes.js",{sha256:"21b5b1664febe4919ce4c50765b25d0a42b60b5687071fa1a10c1efc46f33d6c",
    out:[0,1,2,undefined,4],arity:3}],
  ["asyncitems-bigint.js",{sha256:"5538548a2cb8010f9da53ae55aa09a163a2e893a430513cb58940fad6ef16e71",
    out:[1,2]}],
  ["asyncitems-boolean.js",{sha256:"d19f7c52ae2a78953bb33ee1eb48f162ef3c44c2f5d3aaa0cab786b2440ff7f0",
    out:[1,2]}],
  ["asyncitems-function.js",{sha256:"434117cc6b66e4af1a94188ef78a066162096c1c65c48967fe9b29835f2cdffb",
    out:[1,2]}],
  ["asyncitems-number.js",{sha256:"3e6f6a8ccd497d03bc99b0b9741d3b2084c94db1809a9f9c8992b46170dfa5ae",
    out:[1,2]}],
  ["asyncitems-object-not-arraylike.js",{sha256:"058e0974d61a6ff53ecaf2a07a309d352edfdbad150f9f3b21d0e61e4e189738",
    out:[],arity:3}],
  ["asyncitems-string.js",{sha256:"32b1d12087ff9b21be5e7e6a47883d75e1a7ba15a3ae10f673186a1db6923430",
    out:["t","e","s","t"],chars:true}],
  ["asyncitems-symbol.js",{sha256:"331c303f8277ae06afe2950ac8fb8e8587cb6ea5651a54af2e612b5542c5c8c5",
    out:[1,2]}],
  ["non-iterable-input-with-thenable.js",{sha256:"e8b21077f95f17cc7c833d013d7ae9e18e9eea2406e575cbe4c7a6cac07628f0",
    out:[0,1,2],values:true}],
  ["non-iterable-input.js",{sha256:"1ea13d29aa31ca1617eaf799cc9cc01d9a3ac878a94f93f35c416c14aa8a2cec",
    out:[0,1,2],values:true}],
  ["sync-iterable-input-with-thenable.js",{sha256:"ba10a5d663bcdb08076f968e1d187e91cbd0a5a95c336423b4cf9b704cfbde38",
    out:[0,1,2],values:true,cursor:true,promises:true}],
  ["sync-iterable-input.js",{sha256:"679423352dcd8a5d70cd6ed5b7366b97b3a612b4a3706e6e9143400d537d593c",
    out:[0,1,2],values:true,cursor:true}],
]);

export function copyProfile(path) {
  if (!path.startsWith(root)) return;
  const spec = cases.get(path.slice(root.length));
  if (spec) return spec.values ? "asyncIteratorCopyValues" : "asyncIteratorCopy";
}

export function copyMetadata(row,profile,source) {
  const path = row.path;
  assert.ok(profile && copyProfile(path) === profile,path);
  const spec = cases.get(path.slice(root.length));
  const includes = spec.values ? ["compareArray.js","asyncHelpers.js"] :
    ["asyncHelpers.js","compareArray.js"];
  assert.equal(row.sha256,spec.sha256,path);
  if (source !== undefined) {
    assert.equal(typeof source,"string",path);
    assert.equal(createHash("sha256").update(source).digest("hex"),spec.sha256,path);
  }
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,["async"],["sloppy","strict"],["Array.fromAsync"],includes,
      ["assert.js","sta.js","doneprintHandle.js",...includes]],path);
}

// Do not consume any iterator while taking a snapshot.
const snapshot = array => Array.from({length:array.length},(_,i) => array[i]);
const realm = new Script(`({
  array:Array, promise:Promise.prototype, cursor:Object.getPrototypeOf([].values()),
  chars:Object.getPrototypeOf(""[Symbol.iterator]())
})`);
const afterDone = new Script(`(job => {
  const observed = [];
  Promise.prototype.then.call(job,v => observed.push(v),e => observed.push(null,e));
  return observed;
})`);
const checkpoint = new Script("void 0");
const timeout = { timeout:1000 };

// The first run has no intrinsic wrappers. In a second fresh realm,
// record the native iterator steps, mutations before the first await
// resumes, and the dense result compared by the original assertion.
export function monitorCopy(ctx,path) {
  const spec = cases.get(path.slice(root.length));
  assert.ok(spec,path);
  const {array,promise,cursor,chars} = realm.runInContext(ctx,timeout);
  const events = [], steps = [];
  let input, before, after, job, result, target, running = false;
  const iterable = !!(spec.before || spec.cursor || spec.chars);
  if (iterable) {
    const proto = spec.chars ? chars : cursor;
    proto.next = new Proxy(proto.next,{
      apply(next,self,args) {
        const step = Reflect.apply(next,self,args);
        if (running) {
          if (!target) target = self;
          assert.equal(self,target,path);
          steps.push({done:step.done,value:step.value,early:!job});
        }
        return step;
      }
    });
  }

  ctx.asyncTest = new Proxy(ctx.asyncTest,{
    apply(fn,self,args) {
      events.push("start");
      const value = Reflect.apply(fn,self,args);
      if (spec.before) after = snapshot(input);
      events.push("suspended");
      return value;
    }
  });
  array.fromAsync = new Proxy(array.fromAsync,{
    apply(fn,self,args) {
      events.push("call");
      assert.equal(self,array,path);
      assert.equal(args.length,1,path);
      input = args[0];
      if (spec.before) before = snapshot(input);
      running = true;
      job = Reflect.apply(fn,self,args);
      assert.ok(types.isPromise(job) && Object.getPrototypeOf(job) === promise,path);
      events.push("promise");
      return job;
    }
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      running = false;
      events.push("compare");
      assert.equal(args.length,spec.arity ?? 2,path);
      if (spec.arity === 3) assert.equal(typeof args[2],"string",path);
      result = args[0];
      assert.notEqual(result,input,path);
      assert.notEqual(result,args[1],path);
      for (const xs of [result,args[1]]) {
        assert.ok(Array.isArray(xs) && Object.getPrototypeOf(xs) === array.prototype,path);
        assert.deepEqual(snapshot(xs),spec.out,path);
      }
      for (const [k,v] of spec.out.entries()) {
        assert.deepEqual(Object.getOwnPropertyDescriptor(result,k),
          {value:v,writable:true,enumerable:true,configurable:true},path);
      }
      assert.deepEqual(Object.getOwnPropertyDescriptor(result,"length"),
        {value:spec.out.length,writable:true,enumerable:false,configurable:false},path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.$DONE = new Proxy(ctx.$DONE,{
    apply(fn,self,args) {
      events.push("done");
      assert.equal(args.length,0,path);
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual(events,["start","call","promise","suspended","compare","done"],path);
    assert.deepEqual(before,spec.before,path);
    assert.deepEqual(after,spec.after,path);
    if (iterable) {
      if (spec.cursor) assert.equal(target,input,path);
      assert.equal(steps.length,spec.out.length+1,path);
      for (const [i,step] of steps.entries()) {
        assert.equal(step.done,i === spec.out.length,path);
        assert.equal(step.early,i === 0,path);
        if (spec.promises && i>0 && !step.done)
          assert.ok(types.isPromise(step.value) && Object.getPrototypeOf(step.value) === promise,path);
        else assert.equal(step.value,spec.out[i],path);
      }
    }
    // Attach the extra reaction only after the original Script, the
    // asyncTest callback and the harness have already completed.
    const seen = afterDone.runInContext(ctx,timeout)(job);
    checkpoint.runInContext(ctx,timeout);
    assert.equal(seen.length,1,path);
    assert.equal(seen[0],result,path);
  };
}
