import assert from "node:assert/strict";

const sites = new Map();
const duration = ["years","months","weeks","days","hours","minutes","seconds","milliseconds","microseconds","nanoseconds"];
const time = ["hour","minute","second","millisecond","microsecond","nanosecond"];
const date = ["year","month","monthCode","day"];
const keys = {Duration:duration, PlainTime:time, PlainDate:date,
  PlainDateTime:[...date,...time], PlainMonthDay:["monthCode","day"], PlainYearMonth:date.slice(0,3)};

function add(family,name,calls=1,negativeZeros=0,position=null) {
  const path = "test/built-ins/Temporal/"+family+"/"+name+".js";
  assert.ok(!sites.has(path),path);
  sites.set(path,{profile:"temporalParameters",features:["Temporal"],family,calls,negativeZeros,position});
}

for (const [family,fields,start] of [["Duration",duration,0],["PlainTime",time,0],["PlainDateTime",time,3]]) {
  fields.forEach((field,index) => add(family,field+"-undefined",2,0,start+index));
}
add("Duration","basic",3,10);
add("Duration","lower-limit");
add("PlainTime","basic");
add("PlainTime","negative-zero",1,6);
add("PlainDateTime","basic",9);
add("PlainDateTime","constructor-full");
add("PlainDate","basic");
add("PlainMonthDay","basic",3);
add("PlainYearMonth","basic");

export const parametersSite = path => sites.get(path);

// The uninstrumented run already called the pinned helpers. In an
// independent realm, keep the actual arguments up to the newTarget
// boundary and compare the helper's operands with fresh instance slots.
export function observeParameters({path},script,ctx) {
  const {family,calls,negativeZeros,position} = parametersSite(path);
  const T = ctx.Temporal, H = ctx.TemporalHelpers, original = T[family];
  const fields = keys[family], key = "assert"+family;
  const inputs = [], instances = new Set();
  let current, checks = 0, zeros = 0, first;
  const ctor = new Proxy(original,{
    construct(fn,args,target) {
      assert.equal(target,ctor,path);
      assert.equal(inputs.length,checks,path);
      assert.ok(checks < calls,path);
      const raw = Array.from(args);
      zeros += raw.filter(x => Object.is(x,-0)).length;
      if (position !== null) {
        if (checks === 0) {
          assert.equal(raw.length,position+1,path);
          assert.equal(raw[position],undefined,path);
          assert.ok(raw.slice(0,position).every(Number.isSafeInteger),path);
        } else {
          assert.equal(raw.length,position,path);
          assert.deepEqual(raw,inputs[0].slice(0,position),path);
        }
      }
      inputs.push(raw);
      const obj = Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(obj),original.prototype,path);
      assert.deepEqual(Reflect.ownKeys(obj),[],path);
      assert.ok(!instances.has(obj),path);
      instances.add(obj);
      current = obj;
      return obj;
    }
  });
  T[family] = ctor;
  H[key] = new Proxy(H[key],{apply(fn,self,args) {
    assert.equal(self,H,path);
    assert.equal(inputs.length,checks+1,path);
    assert.equal(args[0],current,path);
    const actual = fields.map(k => current[k]);
    assert.deepEqual(Array.from(args).slice(1,1+fields.length),actual,path);
    assert.ok(actual.every(x => !Object.is(x,-0)),path);
    if (position !== null) {
      if (checks === 0) first = actual;
      else assert.deepEqual(actual,first,path);
    }
    if (family === "PlainMonthDay") {
      const reference = inputs[checks][3] ?? 1972;
      assert.equal(args[4] ?? 1972,reference,path);
      assert.equal(current.calendarId,"iso8601",path);
    }
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    checks++;
    return result;
  }});
  script.runInContext(ctx,{timeout:2000});
  assert.equal(zeros,negativeZeros,path);
  assert.equal(inputs.length,calls,path);
  assert.equal(instances.size,calls,path);
  assert.equal(checks,calls,path);
}
