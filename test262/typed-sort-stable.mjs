import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const file = "test/built-ins/TypedArray/prototype/sort/stability.js";

export function typedSortStableProfile(path) {
  if (path === file) return "typedSortStable";
}

export function typedSortStableMetadata(row,profile) {
  assert.ok(profile && profile === typedSortStableProfile(row.path),row.path);
  const includes = ["testTypedArray.js","compareArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["TypedArray","stable-typedarray-sort"],
      includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedSortStablePlan(row,source,harness,profile) {
  typedSortStableMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path);
}

// Make the order oracle independently of the engine's sorting algorithm.
// Inspect the actual comparator argument pairs without constraining their
// multiplicity. An untouched realm has already executed the entire case.
function observe(ctx,path) {
  const roster = factoryRoster(ctx,false,false,true);
  const forward = Array.from({length:128},(_,i) => i);
  const back = forward.slice().reverse();
  const groups = forward.map(i => i ^ 3);
  const records = new Set();
  let visits = 0, helpersSeen = 0, s, comparator;
  function wrap(base,key,apply) {
    base[key] = new Proxy(base[key],{apply});
  }
  function advance(want,next) {
    assert.equal(s.pc,want,path);
    s.pc = next;
  }
  wrap(ctx.Array,"from",(fn,self,args) => {
    if (!s || args.length !== 2) return Reflect.apply(fn,self,args);
    advance("start","make");
    assert.equal(self,ctx.Array,path);
    assert.deepEqual(Reflect.ownKeys(args[0]),["length"],path);
    assert.equal(args[0].length,128,path);
    let cursor = 0;
    args[1] = new Proxy(args[1],{apply(map,receiver,pair) {
      assert.equal(receiver,undefined,path);
      assert.equal(pair.length,2,path);
      assert.equal(pair[0],undefined,path);
      assert.equal(pair[1],cursor,path);
      const value = Reflect.apply(map,receiver,pair);
      assert.equal(value,cursor++,path);
      return value;
    }});
    s.input = Reflect.apply(fn,self,args);
    assert.equal(cursor,128,path);
    assert.equal(Object.getPrototypeOf(s.input),ctx.Array.prototype,path);
    assert.deepEqual(Array.from(s.input),forward,path);
    assert.ok(!records.has(s.input),path);
    records.add(s.input);
    return s.input;
  });
  wrap(ctx.Array.prototype,"reverse",(fn,self,args) => {
    if (!s || self !== s.input) return Reflect.apply(fn,self,args);
    advance("reverse","make");
    assert.equal(args.length,0,path);
    assert.deepEqual(Array.from(self),forward,path);
    assert.equal(Reflect.apply(fn,self,args),self,path);
    assert.deepEqual(Array.from(self),back,path);
    s.reversed = true;
    return self;
  });
  wrap(Object.getPrototypeOf(ctx.Int8Array.prototype),"sort",(fn,self,args) => {
    advance("sort","compare");
    assert.equal(Object.getPrototypeOf(self),s.C.prototype,path);
    assert.ok(!records.has(self),path);
    records.add(self);
    assert.deepEqual(Array.from(self),s.reversed ? back : forward,path);
    const backing = self.buffer;
    const offset = self.byteOffset;
    assert.equal(args.length,1,path);
    comparator ??= args[0];
    assert.equal(args[0],comparator,path);
    assert.equal(comparator.name,"compare",path);
    let active = true;
    args[0] = new Proxy(comparator,{apply(cmp,receiver,pair) {
      assert.equal(active,true,path);
      assert.equal(receiver,undefined,path);
      assert.equal(pair.length,2,path);
      const [x,y] = pair;
      assert.ok(Number.isInteger(x) && Number.isInteger(y),path);
      assert.ok(Object.is(forward[x],x) && Object.is(forward[y],y),path);
      const actual = Reflect.apply(cmp,receiver,pair);
      assert.equal(actual,Math.floor(x/4)-Math.floor(y/4),path);
      return actual;
    }});
    const result = Reflect.apply(fn,self,args);
    active = false;
    assert.equal(result,self,path);
    assert.equal(result.buffer,backing,path);
    assert.equal(result.byteOffset,offset,path);
    assert.deepEqual(Array.from(result),s.reversed ? groups : forward,path);
    s.result = result;
    return result;
  });
  wrap(ctx,"compareArray",(fn,self,args) => {
    advance("compare","assert");
    assert.equal(args.length,2,path);
    assert.equal(args[0],s.result,path);
    if (!s.reversed) assert.equal(args[1],s.input,path);
    assert.deepEqual(Array.from(args[1]),s.reversed ? groups : forward,path);
    const verdict = Reflect.apply(fn,self,args);
    assert.equal(verdict,true,path);
    return verdict;
  });
  wrap(ctx,"assert",(fn,self,args) => {
    advance("assert",s.reversed ? "done" : "reverse");
    assert.deepEqual(Array.from(args),[true,s.reversed ? "not presorted" : "pre-sorted"],path);
    return Reflect.apply(fn,self,args);
  });
  wrap(ctx,"testWithTypedArrayConstructors",(fn,self,args) => {
    assert.equal(++helpersSeen,1,path);
    assert.equal(args.length,4,path);
    assert.equal(args[1],null,path);
    assert.equal(args[2],null,path);
    assert.deepEqual(Array.from(args[3]),["immutable"],path);
    args[0] = new Proxy(args[0],{apply(body,receiver,pair) {
      const row = roster[visits++];
      assert.equal(pair.length,2,path);
      assert.equal(pair[0],row.ctor,path);
      assert.equal(pair[1].name,row.name,path);
      s = {C:row.ctor,pc:"start",reversed:false};
      const factory = new Proxy(pair[1],{apply(make,that,input) {
        advance("make","sort");
        assert.equal(input.length,1,path);
        assert.equal(input[0],s.input,path);
        assert.deepEqual(Array.from(s.input),s.reversed ? back : forward,path);
        return Reflect.apply(make,that,input);
      }});
      const result = Reflect.apply(body,receiver,[pair[0],factory]);
      assert.equal(s.pc,"done",path);
      assert.deepEqual(Array.from(s.input),back,path);
      s = undefined;
      return result;
    }});
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(helpersSeen,1,path);
    assert.equal(visits,roster.length,path);
    assert.equal(s,undefined,path);
  };
}
