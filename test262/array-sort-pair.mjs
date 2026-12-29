import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";

const profile = "arraySortPairCalls";
const file = "test/built-ins/Array/prototype/sort/bug_596_1.js";
const digest = "08e0aec81605b917b442ea8e8ae6789ee1e49214121b8a540d04cfdcf464cf34";
const spec = {profile,sha256:digest};
const cases = new Map([[file,spec]]);
const modes = ["sloppy","strict"];
const profiles = new Map([[profile,{modes,flags:[],includes:[]}]]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);

export function validateArraySortPair(row, name) {
  assert.deepEqual([row.path,name,row.sha256,row.phase,row.type,row.modes,row.features,
    row.flags,row.includes,row.harness],
    [file,profile,digest,"positive",null,modes,[],[],[],["assert.js","sta.js"]],row.path);
}

function observe(ctx, monitored) {
  let seen = 0, entered = 0, finished = 0;
  const {Array: {prototype}} = ctx;
  if (monitored) prototype.sort = new Proxy(prototype.sort,{apply(fn,self,args) {
    assert.equal(entered++,0,file);
    assert.equal(ctx.counter,0,file);
    assert.equal(args.length,0,file);
    assert.equal(self.length,2,file);
    const one = ctx.object;
    assert.equal(self[0],one,file);
    assert.equal(self[1],one,file);
    assert.equal(one[Symbol.toPrimitive],undefined,file);
    one.toString = new Proxy(one.toString,{apply(convert,receiver,params) {
      assert.equal(receiver,one,file);
      assert.equal(params.length,0,file);
      assert.equal(ctx.counter,seen,file);
      const text = Reflect.apply(convert,receiver,params);
      assert.equal(text,"",file);
      assert.equal(ctx.counter,++seen,file);
      return text;
    }});
    const out = Reflect.apply(fn,self,args);
    assert.equal(out,self,file);
    assert.equal(self.length,2,file);
    assert.equal(self[0],one,file);
    assert.equal(self[1],one,file);
    finished++;
    return out;
  }});
  return result=>{
    assert.equal(result,undefined,file);
    assert.ok(Number.isInteger(ctx.counter) && ctx.counter >= 2 && ctx.counter % 2 === 0,file);
    if (monitored) {
      assert.equal(entered,1,file);
      assert.equal(finished,1,file);
      assert.equal(seen,ctx.counter,file);
    }
  };
}

export function observeArraySortPair({row,profile:name,source},harness) {
  validateArraySortPair(row,name);
  assert.equal(verifyEval(row,name,harness),false,row.path);
  requireSource(row,spec,source);
  for (const mode of row.modes) {
    trace(row,mode,spec,source,ctx=>observe(ctx,false));
    trace(row,mode,spec,source,ctx=>observe(ctx,true));
  }
  return row.modes.length;
}
