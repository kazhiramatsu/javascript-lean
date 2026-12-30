import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainDateTime|PlainMonthDay|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/valueOf\/basic\.js$/;

export function valueOfSite(path) {
  const hit = pattern.exec(path);
  if (hit) return {family:hit[1],profile:"temporalValueOf",features:["Temporal"]};
}

// All eight Scripts also run without instrumentation. In a fresh realm
// track allocation, the receiver of the first conversion and each error.
export function observeValueOf({path},script,ctx) {
  const {family} = valueOfSite(path);
  const ctor = ctx.Temporal[family], proto = ctor.prototype;
  const triple = family === "PlainDateTime";
  const objects = new Set(), errors = new Set();
  let active = false, first, events = "";
  const equality = [];
  function created(obj) {
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.ok(!objects.has(obj),path);
    assert.equal(ctx.Symbol.toPrimitive in obj,false,path);
    assert.equal(events,"",path);
    objects.add(obj);
    first ??= obj;
    return obj;
  }
  if (triple || family === "Instant" || family === "ZonedDateTime") {
    const proxy = new Proxy(ctor,{construct(fn,args,target) {
      assert.equal(target,proxy,path);
      return created(Reflect.construct(fn,args,target));
    }});
    ctx.Temporal[family] = proxy;
  } else {
    wrap(ctor,"from",(fn,self,args)=>{
      assert.equal(self,ctor,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"string",path);
      return created(Reflect.apply(fn,self,args));
    });
  }
  wrap(ctx.assert,"throws",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(active,false,path);
    assert.equal(objects.size,triple ? 3 : 2,path);
    active = true;
    const result = Reflect.apply(fn,self,args);
    assert.equal(active,false,path);
    events += "t";
    return result;
  });
  wrap(proto,"valueOf",(fn,self,args)=>{
    assert.equal(self,first,path);
    assert.equal(active,true,path);
    assert.equal(args.length,0,path);
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      assert.equal(error.constructor,ctx.TypeError,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      active = false;
      throw error;
    }
    assert.fail(path + " valueOf returned");
  });
  wrap(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.equal(active,false,path);
    events += "s";
    equality.push(args[0]);
    return Reflect.apply(fn,self,args);
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(events,triple ? "tsstttttttt" : "tttttssss",path);
  assert.equal(errors.size,triple ? 9 : 5,path);
  assert.deepEqual(equality,triple ? [true,true] : [true,false,false,true],path);
}
