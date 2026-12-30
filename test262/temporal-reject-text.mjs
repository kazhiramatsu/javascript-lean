import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const route = /^test\/built-ins\/Temporal\/(Duration|PlainDate|PlainDateTime|PlainTime|PlainYearMonth)\/(prototype\/)?(add|subtract|compare|from)\/argument-string-([a-z-]+)\.js$/;
const allowed = {
  "Duration.from":["invalid","is-infinity","fractional-with-zero-subparts"],
  "PlainTime.add":["duration-too-large"],
  "PlainTime.subtract":["duration-too-large"],
  "PlainTime.from":["trailing-junk"],
  "PlainDate.add":["invalid"],
  "PlainDate.from":["trailing-junk"],
  "PlainDateTime.compare":["invalid"],
  "PlainYearMonth.from":["trailing-junk"],
};
export function rejectTextSite(path) {
  const hit = route.exec(path);
  if (!hit) return;
  const [,family,proto,method,kind] = hit;
  if (!!proto !== (method === "add" || method === "subtract")) return;
  if (!allowed[family+"."+method]?.includes(kind)) return;
  const arrow = family === "PlainDate" || (family === "PlainTime" && method === "from");
  return {profile:"temporalRejectText",family,method,kind,features:arrow ? ["Temporal","arrow-function"] : ["Temporal"]};
}

// Check evaluated strings and compare operand positions. Do not derive a
// rejection from a failed parser in the runtime observer.
export function observeRejectText({path},script,ctx) {
  const {family,method,kind} = rejectTextSite(path);
  const ctor = ctx.Temporal[family], proto = ctor.prototype;
  const pair = method === "compare", member = method === "add" || method === "subtract";
  const nines = kind === "is-infinity", ones = kind === "duration-too-large";
  const inputs = [], errors = new Set();
  let fixture, repeated, count = 0, pending = false, numbers = 0;
  if (ones || nines) {
    wrap(ctx.String.prototype,"repeat",(fn,self,args)=>{
      assert.equal(repeated,undefined,path);
      assert.equal(self,ones ? "1" : "9",path);
      assert.deepEqual(Array.from(args),[1000],path);
      repeated = Reflect.apply(fn,self,args);
      assert.equal(repeated,self.repeat(args[0]),path);
      return repeated;
    });
    if (ones) wrap(ctx,"Number",(fn,self,args)=>{
      assert.equal(args.length,1,path);
      assert.equal(args[0],repeated,path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(value,Infinity,path);
      numbers++;
      return value;
    });
  }
  wrap(ctx.assert,"throws",(fn,self,args)=>{
    assert.equal(args[0],ctx.RangeError,path);
    assert.equal(pending,false,path);
    pending = true;
    const result = Reflect.apply(fn,self,args);
    assert.equal(pending,false,path);
    count++;
    return result;
  });
  wrap(member ? proto : ctor,method,(fn,self,args)=>{
    assert.ok(pending,path);
    assert.equal(args.length,pair ? 2 : 1,path);
    if (!member) assert.equal(self,ctor,path);
    if (pair || member) {
      const other = member ? self : args[inputs.length];
      assert.equal(Object.getPrototypeOf(other),proto,path);
      fixture ??= other;
      assert.equal(other,fixture,path);
    }
    const input = args[pair ? 1-inputs.length : 0];
    assert.equal(typeof input,"string",path);
    try { Reflect.apply(fn,self,args); }
    catch (e) {
      assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      inputs.push(input);
      pending = false;
      throw e;
    }
    assert.fail("expected RangeError in "+path);
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(count,inputs.length,path);
  assert.equal(numbers,Number(ones),path);
  if (ones) assert.deepEqual(inputs,["PT"+repeated+"S"],path);
  else if (nines) {
    const expected = ["Y","M","W","D","H","M","S"].map((u,i)=>(i<4?"P":"PT")+repeated+u);
    assert.deepEqual(inputs,expected,path);
  } else if (family === "Duration") {
    const original = new Script(kind === "invalid" ? "tests" : "invalid").runInContext(ctx,{timeout:1000});
    assert.ok(original.length > 0,path);
    assert.deepEqual(inputs,Array.from(original),path);
  } else assert.equal(count,pair ? 2 : 1,path);
}
