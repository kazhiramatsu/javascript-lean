import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";

const profile = "arrayWithLimits";
const cases = new Map([
  ["test/built-ins/Array/prototype/with/index-bigger-or-eq-than-length.js",
    {profile,sha256:"e5b94e61665232f16081f51fbf43a976fb2086ebf14b8b9b664564578e118961",negative:false}],
  ["test/built-ins/Array/prototype/with/index-smaller-than-minus-length.js",
    {profile,sha256:"970e1f550fa6d999a3df154c3b9658ea70e764dc78fe4bbca425850407eaf845",negative:true}]
]);
const modes = ["sloppy","strict"];
const profiles = new Map([[profile,{modes,flags:[],includes:[]}]]);
const {verifyEval,requireSource,trace} = pinned(cases,profiles);

export function validateArrayWithLimits(row, name) {
  const spec = cases.get(row.path);
  assert.ok(spec,row.path);
  assert.deepEqual([name,row.sha256,row.phase,row.type,row.modes,row.features,
    row.flags,row.includes,row.harness],
    [profile,spec.sha256,"positive",null,modes,["change-array-by-copy","exponentiation"],
      [],[],["assert.js","sta.js"]],row.path);
}

function monitor(ctx,path,negative) {
  // "power" means the final, already adjusted binary64 argument. The
  // condition is on ToIntegerOrInfinity here, including both infinities.
  const indices = negative ? [-3,-4,-10,"power",-Infinity] : [3,10,"power",Infinity];
  const seen = new Set();
  const proto = ctx.Array.prototype;
  let entered = 0, completed = 0;
  proto.with = new Proxy(proto.with,{apply(fn,self,args) {
    const step = indices[entered++];
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.deepEqual(Array.from(self),[0,1,2],path);
    assert.ok(!seen.has(self),path);
    seen.add(self);
    assert.equal(args.length,2,path);
    assert.equal(args[1],7,path);
    const x = args[0];
    if (step === "power") {
      assert.equal(typeof x,"number",path);
      const i = Math.trunc(x);
      assert.ok(i < -self.length || i >= self.length,path);
    } else assert.equal(x,step,path);
    try {
      const out = Reflect.apply(fn,self,args);
      assert.equal(step,-3,path);
      assert.ok(!seen.has(out) && Array.isArray(out),path);
      assert.equal(Object.getPrototypeOf(out),proto,path);
      assert.deepEqual(Array.from(out),[7,1,2],path);
      seen.add(out);
      completed++;
      return out;
    } catch (error) {
      assert.notEqual(step,-3,path);
      assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
      assert.ok(!seen.has(error),path);
      seen.add(error);
      completed++;
      throw error;
    } finally {
      assert.deepEqual(Array.from(self),[0,1,2],path);
    }
  }});
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(entered,indices.length,path);
    assert.equal(completed,entered,path);
  };
}

export function observeArrayWithLimits({row,profile:name,source},harness) {
  const spec = cases.get(row.path);
  validateArrayWithLimits(row,name);
  assert.equal(verifyEval(row,name,harness),false,row.path);
  requireSource(row,spec,source);
  for (const mode of row.modes) {
    trace(row,mode,spec,source,()=>result=>assert.equal(result,undefined,row.path));
    trace(row,mode,spec,source,ctx=>monitor(ctx,row.path,spec.negative));
  }
  return row.modes.length;
}
