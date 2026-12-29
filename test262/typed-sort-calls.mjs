import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const cases = new Map([
  ["test/built-ins/TypedArray/prototype/sort/BigInt/comparefn-call-throws.js",{digest:"74825141a5c1f38204d412b7b1318cb639be8c17ca46d560a7c5c3c767a8c686",big:true,stop:true}],
  ["test/built-ins/TypedArray/prototype/sort/BigInt/comparefn-calls.js",{digest:"a0eed5425635898bcc87db45acf8d24999bef4dd9bb6f669f3c904090272d0ac",big:true,stop:false}],
  ["test/built-ins/TypedArray/prototype/sort/comparefn-call-throws.js",{digest:"9173cc1428ac403c83c3bd1108ae3896ba7a4c23e9e223c7727285dd1292aedb",big:false,stop:true}],
  ["test/built-ins/TypedArray/prototype/sort/comparefn-calls.js",{digest:"1e0143bde64a659b70ce6acc1513c8aea491653ba87a1ba6303a1e738c242c50",big:false,stop:false}],
]);
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

export const typedSortCallsPaths = Array.from(cases.keys());
export function typedSortCallsProfile(path) {
  if (cases.has(path)) return "typedSortCalls";
}
export function validateTypedSortCalls(row,profile) {
  const {path} = row;
  assert.equal(profile,"typedSortCalls",path);
  assert.equal(profile,typedSortCallsProfile(path),path);
  const {big,digest} = cases.get(path);
  assert.equal(row.sha256,digest,path);
  const features = big ? ["BigInt","TypedArray"] : ["TypedArray"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],features,["testTypedArray.js"],
      Array.from(helpers.keys())],path);
}

function observe(ctx,path,strict,{big,stop}) {
  const roster = factoryRoster(ctx,big,false,true);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const sample = (stop ? [42,43,44,45,46] : [42,42,42,42,42]).map(big ? BigInt : Number);
  const expectedThis = strict ? undefined : new Script("globalThis").runInContext(ctx,{timeout:1000});
  let helpersSeen = 0, visits = 0, s;
  const records = new Set();
  function hook(target,key,apply) {
    target[key] = new Proxy(target[key],{apply});
  }
  hook(ctx,helper,(fn,self,args) => {
    assert.equal(++helpersSeen,1,path);
    assert.equal(args.length,4,path);
    assert.equal(args[1],null,path);
    assert.equal(args[2],null,path);
    assert.deepEqual(Array.from(args[3]),["immutable"],path);
    if (!stop) assert.equal(ctx.expectedThis,expectedThis,path);
    args[0] = new Proxy(args[0],{apply(body,receiver,pair) {
      const row = roster[visits++];
      assert.equal(pair.length,2,path);
      assert.equal(pair[0],row.ctor,path);
      assert.equal(pair[1].name,row.name,path);
      s = {C:row.ctor,made:0,sorted:0,calls:0,seen:[],checks:0,done:false};
      const factory = new Proxy(pair[1],{apply(make,that,input) {
        assert.equal(++s.made,1,path);
        assert.equal(input.length,1,path);
        assert.deepEqual(Array.from(input[0]),sample,path);
        return Reflect.apply(make,that,input);
      }});
      const value = Reflect.apply(body,receiver,[pair[0],factory]);
      assert.equal(s.made,1,path);
      assert.equal(s.sorted,1,path);
      assert.ok(s.calls > 0,path);
      assert.equal(s.done,true,path);
      assert.equal(s.checks,stop ? 1 : 4*s.calls,path);
      s = undefined;
      return value;
    }});
    return Reflect.apply(fn,self,args);
  });
  hook(ctx.Array.prototype,"push",(fn,self,args) => {
    if (!s?.pair || stop) return Reflect.apply(fn,self,args);
    assert.equal(args.length,1,path);
    s.log ??= self;
    assert.equal(self,s.log,path);
    assert.equal(self.length,s.seen.length,path);
    const entry = args[0];
    assert.ok(Array.isArray(entry),path);
    assert.equal(entry.length,2,path);
    assert.equal(entry[0],expectedThis,path);
    assert.equal(entry[1].length,2,path);
    assert.equal(entry[1][0],s.pair[0],path);
    assert.equal(entry[1][1],s.pair[1],path);
    assert.ok(!records.has(entry) && !records.has(entry[1]),path);
    records.add(entry);
    records.add(entry[1]);
    s.seen.push(entry);
    const length = Reflect.apply(fn,self,args);
    assert.equal(length,s.seen.length,path);
    return length;
  });
  hook(Object.getPrototypeOf(ctx.Int8Array.prototype),"sort",(fn,self,args) => {
    assert.equal(s.made,1,path);
    assert.equal(++s.sorted,1,path);
    assert.equal(Object.getPrototypeOf(self),s.C.prototype,path);
    assert.deepEqual(Array.from(self),sample,path);
    const buffer = self.buffer;
    assert.equal(args.length,1,path);
    assert.equal(args[0].name,"comparefn",path);
    s.sorting = true;
    args[0] = new Proxy(args[0],{apply(cmp,receiver,pair) {
      assert.equal(s.sorting,true,path);
      assert.equal(receiver,undefined,path);
      assert.equal(pair.length,2,path);
      for (const v of pair) assert.ok(sample.includes(v),path);
      ++s.calls;
      s.pair = pair;
      if (stop) {
        assert.equal(s.calls,1,path);
        try { Reflect.apply(cmp,receiver,pair); }
        catch (err) {
          assert.equal(Object.getPrototypeOf(err),ctx.Test262Error.prototype,path);
          s.thrown = err;
          throw err;
        }
        assert.fail(path);
      }
      const value = Reflect.apply(cmp,receiver,pair);
      assert.equal(value,undefined,path);
      assert.equal(s.calls,s.seen.length,path);
      s.pair = undefined;
      return value;
    }});
    try {
      const sorted = Reflect.apply(fn,self,args);
      assert.equal(stop,false,path);
      assert.equal(sorted,self,path);
      return sorted;
    } catch (err) {
      assert.ok(stop && s.thrown && err === s.thrown,path);
      assert.equal(s.calls,1,path);
      throw err;
    } finally {
      s.sorting = false;
      assert.equal(self.buffer,buffer,path);
      assert.deepEqual(Array.from(self),sample,path);
    }
  });
  hook(ctx.assert,"throws",(fn,self,args) => {
    assert.ok(stop && s && !s.caught,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctx.Test262Error,path);
    const result = Reflect.apply(fn,self,args);
    assert.ok(s.thrown,path);
    s.caught = true;
    return result;
  });
  hook(ctx.assert,"sameValue",(fn,self,args) => {
    if (stop) {
      assert.equal(s.caught,true,path);
      assert.deepEqual(Array.from(args),[1,1,"immediately returned"],path);
      s.done = true;
    } else {
      assert.equal(s.forEach,true,path);
      assert.equal(s.cursor,Math.floor(s.checks/4),path);
      assert.equal(args.length,3,path);
      const n = s.checks % 4;
      const expected = [expectedThis,2,sample[0],sample[0]][n];
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      assert.equal(args[2],["comparefn is called no specific this",
        "comparefn is always called with 2 args","x is a listed value","y is a listed value"][n],path);
    }
    ++s.checks;
    return Reflect.apply(fn,self,args);
  });
  hook(ctx,"assert",(fn,self,args) => {
    assert.ok(!stop && s && !s.tested && s.calls > 0,path);
    assert.deepEqual(Array.from(args),[true,"calls comparefn"],path);
    assert.equal(s.log.length,s.calls,path);
    s.tested = true;
    return Reflect.apply(fn,self,args);
  });
  hook(ctx.Array.prototype,"forEach",(fn,self,args) => {
    if (!s || self !== s.log) return Reflect.apply(fn,self,args);
    assert.equal(s.tested,true,path);
    assert.equal(s.done,false,path);
    assert.equal(args.length,1,path);
    s.forEach = true;
    s.cursor = 0;
    args[0] = new Proxy(args[0],{apply(test,that,triple) {
      assert.equal(triple.length,3,path);
      assert.equal(triple[2],s.log,path);
      assert.equal(triple[1],s.cursor,path);
      assert.equal(triple[0],s.seen[s.cursor],path);
      const result = Reflect.apply(test,that,triple);
      assert.equal(s.checks,4*++s.cursor,path);
      return result;
    }});
    const value = Reflect.apply(fn,self,args);
    assert.equal(s.cursor,s.calls,path);
    s.forEach = false;
    s.done = true;
    return value;
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(helpersSeen,1,path);
    assert.equal(visits,roster.length,path);
    assert.equal(s,undefined,path);
  };
}

function fresh(row,harness) {
  const ctx = scriptContext();
  for (const name of row.harness)
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  return ctx;
}

export function observeTypedSortCalls({row,source,profile},harness) {
  validateTypedSortCalls(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = cases.get(row.path);
  for (const mode of row.modes) {
    const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(raw,{filename:row.path});
    const run = ctx => script.runInContext(ctx,{timeout:1000});
    assert.equal(run(fresh(row,harness)),undefined,row.path);
    const ctx = fresh(row,harness);
    const check = observe(ctx,row.path,mode === "strict",info);
    check(run(ctx));
  }
  return row.modes.length;
}
