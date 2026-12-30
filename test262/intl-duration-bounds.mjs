import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {watchDurationBag} from "./intl-duration-reject.mjs";

// Instrument a second, independent realm. Rows are in source iteration order.
// A RangeError must be the same abrupt completion caught by assert.throws.
// A successful string is consumed by typeof, without assuming locale data.
export function observeDurationBounds(ctx,path,rows) {
  const seen=new Set(), errors=new Set(), undo=[];
  const service=ctx.Intl.DurationFormat;
  let receiver, index=0, phase="new";
  function ready() { return index===rows.length?"done":rows[index].valid?"call":"throws"; }
  hookNumberUnit(undo,ctx.Intl,"DurationFormat",{
    construct(fn,args,target) {
      assert.equal(phase,"new",path);
      assert.equal(args.length,0,path);
      assert.equal(target,ctx.Intl.DurationFormat,path);
      receiver=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(receiver),service.prototype,path);
      phase=ready();
      return receiver;
    }
  },path);
  hookNumberUnit(undo,service.prototype,"format",{
    apply(fn,self,args) {
      assert.equal(phase,"call",path);
      assert.equal(receiver,self,path);
      assert.equal(args.length,1,path);
      const row=rows[index];
      assert.ok(!seen.has(args[0]),path);
      seen.add(args[0]);
      const watched=watchDurationBag(ctx,path,args[0],row.bag);
      phase="inside";
      let answer;
      try {
        answer=Reflect.apply(fn,self,[watched.proxy]);
      } catch(error) {
        assert.equal(row.valid,false,path);
        watched.readThrough();
        assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
        assert.ok(!errors.has(error),path);
        errors.add(error);
        phase="thrown";
        throw error;
      }
      assert.equal(row.valid,true,path);
      watched.readThrough();
      assert.equal(typeof answer,"string",path);
      phase="assert";
      return answer;
    }
  },path);
  hookNumberUnit(undo,ctx.assert,"throws",{
    apply(fn,self,args) {
      assert.equal(phase,"throws",path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(args[1].length,0,path);
      assert.equal(args[2],rows[index].message,path);
      phase="call";
      const out=Reflect.apply(fn,self,args);
      assert.equal(phase,"thrown",path);
      index++;
      phase=ready();
      return out;
    }
  },path);
  hookNumberUnit(undo,ctx.assert,"sameValue",{
    apply(fn,self,args) {
      assert.equal(phase,"assert",path);
      assert.deepEqual(Array.from(args),["string","string",rows[index].message],path);
      const out=Reflect.apply(fn,self,args);
      index++;
      phase=ready();
      return out;
    }
  },path);
  return instance=>{
    assert.equal(instance,receiver,path);
    assert.equal(phase,"done",path);
    assert.equal(index,rows.length,path);
    assert.equal(seen.size,rows.length,path);
    assert.equal(errors.size,rows.filter(row=>!row.valid).length,path);
    for(const restore of undo) restore();
    return index;
  };
}

export function durationRow(unit,value,valid) {
  const prefix=valid?"doesn't throw":"throws";
  return {valid,bag:{[unit]:value},message:'Duration "' + unit + '" ' + prefix + ' when value is ' + String(value)};
}
