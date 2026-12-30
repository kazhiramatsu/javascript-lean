import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {traceInvocation} from "./intl-test-string.mjs";

const files=new Map([
  ["test/intl402/DurationFormat/constructor-options-defaults.js","cdc00ea0784f5931ce41e0fa850e6f3a0201129323e76003589083a49106240c"]
]);
export const intlDurationOptsSite=path=>files.has(path);
export function intlDurationOptsMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDurationOpts",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],["testIntl.js"],
      ["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

// For this choice the style is long iff [[TwoDigitHours]] is false.
// Require the condition in each realm before running any of the 99 trials.
export function preflightIntlDurationOpts(ctx,path) {
  assert.ok(files.has(path),path);
  const {hours}=new ctx.Intl.DurationFormat(undefined,{hours:"long"}).resolvedOptions();
  assert.equal(hours,"long",path+" requires TwoDigitHours=false");
  return hours;
}
const units=["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const full=["localeMatcher","numberingSystem","style",
  ...units.flatMap(k=>[k,k+"Display"]),"fractionalDigits"];
const plan=units.map((k,i)=>{
  const v=["long","short","narrow"];
  if(i>=4) v.push("numeric");
  if(i>=4&&i<7) v.push("2-digit");
  return [k,v,"short"];
});

export function traceIntlDurationOpts(ctx,script,path) {
  preflightIntlDurationOpts(ctx,path);
  const undo=[],seen=new Set();
  let site=0,calls=0,failures=0,count=0;
  try {
    hookNumberUnit(undo,ctx.Intl,"DurationFormat",{
      construct(fn,args,target) {
        const current=plan[site][0], got=[];
        const options=new Proxy(args[1],{get(o,k,r) {
          got.push(k);
          return Reflect.get(o,k,r);
        }});
        let object;
        calls++;
        try {
          object=Reflect.construct(fn,[args[0],options],target);
        } catch(error) {
          assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
          assert.deepEqual(got,full.slice(0,full.indexOf(current)+1),path);
          failures++;
          throw error;
        }
        assert.deepEqual(got,full,path);
        return object;
      }
    },path);
    hookNumberUnit(undo,ctx,"testOption",{
      apply(fn,self,args) {
        assert.ok(site<plan.length,path);
        count+=traceInvocation(ctx,path,fn,self,args,ctx.Intl.DurationFormat,plan[site],seen);
        site++;
        return undefined;
      }
    },path);
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.deepEqual([site,count,calls,failures],[10,99,99,40],path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
