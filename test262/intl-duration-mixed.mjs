import assert from "node:assert/strict";
import {Script} from "node:vm";
import {watchDurationBag} from "./intl-duration-reject.mjs";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
    ["test/intl402/DurationFormat/prototype/format/duration-out-of-range-4.js","5788e24e5e270a3dc009d5487e0bb3604ee3cfb62da66630b4cf6bebcad2a5f5"]
]);
export const intlDurationMixedSite=path=>files.has(path);
export function intlDurationMixedMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDurationMixed",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}


const ms=4503599627370497024n, us=4503599627370494951424n;
const fields={milliseconds:Number(ms),microseconds:Number(us)};
const max=Number.MAX_SAFE_INTEGER;
const first="Naive approach incorrectly computes duration seconds as out-of-range";
const second="Exact approach correctly computes duration seconds as in-range";
const steps=[
  ["trunc",[max+1],max+1],
  ["isSafeInteger",[max+1],false],
  ["sameValue",[false,false,first],undefined],
  ["BigInt",[fields.milliseconds],ms],
  ["Number",[ms/1000n],Number(ms/1000n)],
  ["BigInt",[fields.microseconds],us],
  ["Number",[us/1000000n],Number(us/1000000n)],
  ["trunc",[0.975424],0],
  ["Number",[max],max],
  ["isSafeInteger",[max],true],
  ["sameValue",[true,true,second],undefined],
  ["format"]
];

// Compare both the untouched Script and a replay of the exact prefix
// ending in the failing format call. Keep the first two assertions.
// The third assertion and its JSON diagnostic must remain unreachable.
export function observeIntlDurationMixed(script,path,fresh) {
  const ordinary=fresh();
  assert.throws(()=>script.runInContext(ordinary,{timeout:3000}),err=>
    Object.getPrototypeOf(err)===ordinary.RangeError.prototype &&
    err.message==="Invalid object : #<Object>",path);
  const ctx=fresh();
  let reason;
  assert.ok(files.has(path),path);
  const undo=[];
  let at=-1, instance, bag;
  hookNumberUnit(undo,ctx.Intl,"DurationFormat",{
    construct(fn,args,target) {
      assert.equal(at,-1,path);
      assert.equal(target,ctx.Intl.DurationFormat,path);
      assert.equal(args.length,0,path);
      instance=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(instance),fn.prototype,path);
      at=0;
      return instance;
    }
  },path);
  const scalar=(obj,key)=>{
    hookNumberUnit(undo,obj,key,{
      apply(fn,self,args) {
        assert.equal(key,steps[at]?.[0],path);
        const [,input,want]=steps[at++];
        assert.deepEqual(Array.from(args),input,path);
        const actual=Reflect.apply(fn,self,args);
        assert.equal(actual,want,path);
        return actual;
      }
    },path);
  };
  scalar(ctx.Math,"trunc");
  scalar(ctx.Number,"isSafeInteger");
  scalar(ctx,"BigInt");
  scalar(ctx,"Number");
  scalar(ctx.assert,"sameValue");
  hookNumberUnit(undo,ctx.Intl.DurationFormat.prototype,"format",{
    apply(fn,self,args) {
      assert.equal(steps[at++]?.[0],"format",path);
      assert.equal(self,instance,path);
      assert.equal(args.length,1,path);
      bag=args[0];
      const seen=watchDurationBag(ctx,path,bag,fields);
      try {
        Reflect.apply(fn,self,[seen.proxy]);
      } catch (err) {
        assert.equal(Object.getPrototypeOf(err),ctx.RangeError.prototype,path);
        seen.readThrough();
        reason=err;
        throw err;
      }
      assert.fail("expected the mixed-unit range error");
    }
  },path);
  hookNumberUnit(undo,ctx.JSON,"stringify",{
    apply() { assert.fail("unreachable diagnostic for "+path); }
  },path);
  try {
    assert.throws(()=>script.runInContext(ctx,{timeout:3000}),e=>e===reason,path);
    assert.ok(reason,path);
    assert.equal(at,steps.length,path);
    const final=new Script("[df,duration,durationSecondsNaive,durationSecondsExact]")
      .runInContext(ctx,{timeout:1000});
    assert.equal(final[0],instance,path);
    assert.equal(final[1],bag,path);
    assert.equal(final[2],max+1,path);
    assert.equal(final[3],max,path);
    return 2;
  } finally {
    for(const restore of undo) restore();
  }
}
