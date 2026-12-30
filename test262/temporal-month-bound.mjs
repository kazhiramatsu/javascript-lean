import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/intl402\/Temporal\/PlainMonthDay\/from\/(buddhist|chinese|coptic|dangi|ethioaa|ethiopic|gregory|indian|islamic-civil|islamic-tbla|islamic-umalqura|japanese|persian|roc)-invalid-month-code-m(13|14)\.js$/;

export function monthBoundSite(path) {
  const hit = shape.exec(path);
  if (!hit) return;
  const [,calendar,number] = hit;
  const extra = ["coptic","ethioaa","ethiopic"].includes(calendar);
  if (number !== (extra ? "14" : "13")) return;
  return {profile:"temporalMonthBound",features:["Temporal","Intl.Era-monthcode"],calendar,code:"M"+number};
}

// Only the second realm observes the arguments and the thrown object.
// The actual intrinsic call remains responsible for the RangeError.
export function observeMonthBound(row,script,ctx) {
  const {path} = row, {calendar,code} = monthBoundSite(path);
  const C = ctx.Temporal.PlainMonthDay, seen = new Set();
  const modes = [undefined,"constrain","reject"];
  const messages = [
    code+" should not be a valid month code for "+calendar+" calendar",
    code+" should not be valid for "+calendar+" calendar even with constrain overflow",
    code+" should not be valid for "+calendar+" calendar with reject overflow",
  ];
  function fresh(value,proto) {
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.ok(!seen.has(value),path);
    seen.add(value);
  }
  const original = C.from, check = ctx.assert.throws;
  let index = 0, active = false, thrown;
  C.from = new Proxy(original,{apply(fn,self,args) {
    assert.ok(active && thrown === undefined,path);
    assert.equal(self,C,path);
    const [fields,options] = args;
    fresh(fields,ctx.Object.prototype);
    assert.deepEqual(Reflect.ownKeys(fields),["calendar","monthCode","day"],path);
    assert.deepEqual([fields.calendar,fields.monthCode,fields.day],[calendar,code,1],path);
    assert.equal(args.length,index===0?1:2,path);
    if (options !== undefined) {
      fresh(options,ctx.Object.prototype);
      assert.deepEqual(Reflect.ownKeys(options),["overflow"],path);
      assert.equal(options.overflow,modes[index],path);
    } else assert.equal(index,0,path);
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      fresh(error,ctx.RangeError.prototype);
      assert.equal(error.constructor,ctx.RangeError,path);
      thrown = error;
      throw error;
    }
    assert.fail(path);
  }});
  ctx.assert.throws = new Proxy(check,{apply(fn,self,args) {
    assert.ok(!active && index < modes.length,path);
    const [ctor,call,message] = args;
    assert.equal(ctor,ctx.RangeError,path);
    assert.equal(message,messages[index],path);
    active = true;
    const value = Reflect.apply(fn,self,[ctor,()=>{
      try { call(); }
      catch (error) {
        assert.equal(error,thrown,path);
        throw error;
      }
    },message]);
    assert.ok(thrown,path);
    active = false;
    thrown = undefined;
    index++;
    return value;
  }});
  try {
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(index,modes.length,path);
    assert.equal(seen.size,8,path);
    assert.equal(new Script("calendar").runInContext(ctx,{timeout:1000}),calendar,path);
  } finally {
    C.from = original;
    ctx.assert.throws = check;
  }
}
