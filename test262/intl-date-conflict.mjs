import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {dateOptionKeys,checkedDateOptions} from "./intl-date-offset.mjs";
const files=new Map([
  ["test/intl402/DateTimeFormat/constructor-options-invalid-explicit-components.js","fed8854156e2c206fadc3a2b485f2b0faba291dc0af67dedf48274d2a8554425"],
  ["test/intl402/DateTimeFormat/constructor-options-style-conflict.js","17f35ea77d373bd82b8370a3560899c1a2f4cc99c8e6fdbb71fa058e76b8baa1"]
]);
export const intlDateConflictSite=path=>files.has(path);
export function intlDateConflictMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDateConflict",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function schedule(computed) {
  const styles=["dateStyle","timeStyle"], components=dateOptionKeys.slice(6,17);
  function entry(style,key) {
    const width=computed?"short":"long";
    const value=key==="fractionalSecondDigits"?(computed?3:1):
      key==="weekday"||key==="era"||key==="dayPeriod"?width:
      key==="timeZoneName"?"short":"numeric";
    const options=computed?{[key]:value,[style]:"short"}:{[style]:"full",[key]:value};
    const label=computed?'new Intl.DateTimeFormat("en", { '+key+': "'+value+'",  '+style+
      ': "short" }) throws TypeError':style+"-"+key+":";
    return {options,label};
  }
  return computed?components.flatMap(key=>styles.map(style=>entry(style,key))):
    styles.flatMap(style=>components.map(key=>entry(style,key)));
}

export function traceIntlDateConflict(ctx,script,path) {
  assert.ok(files.has(path),path);
  const computed=path.endsWith("/constructor-options-style-conflict.js");
  const plan=schedule(computed), undo=[], seen=new Set(), errors=new Set();
  let index=0, phase="assert";
  try {
    hookNumberUnit(undo,ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(phase,"assert",path);
        assert.ok(index<plan.length,path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],ctx.TypeError,path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(args[2],plan[index].label,path);
        phase="call";
        const out=Reflect.apply(fn,self,args);
        assert.equal(phase,"caught",path);
        index++; phase="assert";
        return out;
      }
    },path);
    hookNumberUnit(undo,ctx.Intl,"DateTimeFormat",{
      construct(fn,args,target) {
        assert.equal(phase,"call",path);
        assert.equal(target,ctx.Intl.DateTimeFormat,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],computed?"en":undefined,path);
        assert.ok(!seen.has(args[1]),path);
        seen.add(args[1]);
        const bag=checkedDateOptions(ctx,path,args[1],plan[index].options);
        phase="construct";
        try { Reflect.construct(fn,[args[0],bag.proxy],target); }
        catch(error) {
          bag.at(dateOptionKeys.length);
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          assert.equal(error.constructor,ctx.TypeError,path);
          assert.ok(!errors.has(error),path);
          errors.add(error);
          phase="caught";
          throw error;
        }
        assert.fail("expected style conflict at "+path);
      }
    },path);
    assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    assert.equal(phase,"assert",path);
    assert.equal(index,22,path);
    assert.equal(errors.size,index,path);
    return index;
  } finally {
    for(const restore of undo) restore();
  }
}
