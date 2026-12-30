import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainTime|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/(get-prototype-from-constructor-throws|subclass)\.js$/;

export function targetSite(path) {
  const m = pattern.exec(path);
  if (!m) return;
  const [,family,kind] = m;
  const subclass = kind === "subclass";
  const epoch = family === "Instant" || family === "ZonedDateTime";
  return { family, subclass, epoch, features:["Temporal"],
    profile:subclass && !epoch ? "temporalTargetHelper" : "temporalTarget" };
}

function throwsThrough(family,script,ctx,path) {
  const log = [];
  let bound, thrown;
  wrap(ctx.Object,"defineProperty",(fn,self,args) => {
    assert.equal(self,ctx.Object,path);
    const [target,key,descriptor] = args;
    assert.equal(key,"prototype",path);
    assert.equal(Object.hasOwn(target,key),false,path);
    assert.equal(Object.getPrototypeOf(target),ctx.Function.prototype,path);
    assert.equal(target.name,"bound ",path);
    assert.equal(target.length,0,path);
    assert.deepEqual(Reflect.ownKeys(descriptor),["get"],path);
    const getter = new Proxy(descriptor.get,{apply(original,receiver,values) {
      log.push("getter");
      assert.equal(receiver,target,path);
      assert.equal(values.length,0,path);
      try { Reflect.apply(original,receiver,values); }
      catch (error) {
        thrown = error;
        assert.equal(Object.getPrototypeOf(error),ctx.Test262Error.prototype,path);
        assert.equal(error.constructor,ctx.Test262Error,path);
        assert.equal(error.message,"",path);
        log.push("throw");
        throw error;
      }
      assert.fail(path);
    }});
    bound = Reflect.apply(fn,self,[target,key,{get:getter}]);
    assert.equal(target,bound,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(bound,key),
      {get:getter,set:undefined,enumerable:false,configurable:false},path);
    log.push("defined");
    return bound;
  });
  wrap(ctx.Reflect,"construct",(fn,self,args) => {
    assert.equal(self,ctx.Reflect,path);
    assert.equal(args[0],ctx.Temporal[family],path);
    assert.equal(args[2],bound,path);
    const values = args[1];
    assert.equal(Object.getPrototypeOf(values),ctx.Array.prototype,path);
    const array = new Proxy(values,{get(target,key,receiver) {
      log.push(key);
      return Reflect.get(target,key,receiver);
    }});
    log.push("construct");
    try { Reflect.apply(fn,self,[args[0],array,bound]); }
    catch (error) {
      assert.ok(thrown && error === thrown,path);
      assert.deepEqual(log,["defined","assert","construct","length",
        ...Array.from({length:values.length},(_,i)=>String(i)),"getter","throw"],path);
      log.push("propagated");
      throw error;
    }
    assert.fail(path);
  });
  wrap(ctx.assert,"throws",(fn,self,args) => {
    assert.equal(args[0],ctx.Test262Error,path);
    log.push("assert");
    const callback = new Proxy(args[1],{apply(body,receiver,actual) {
      try { Reflect.apply(body,receiver,actual); }
      catch (error) {
        assert.ok(thrown && error === thrown,path);
        log.push("caught");
        throw error;
      }
      assert.fail(path);
    }});
    return Reflect.apply(fn,self,[args[0],callback]);
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(log.filter(k=>k === "getter").length,1,path);
  assert.deepEqual(log.slice(-2),["propagated","caught"],path);
}

function derived(family,epoch,script,ctx,path) {
  const Base = ctx.Temporal[family];
  let subclass, result;
  const proxy = new Proxy(Base,{construct(fn,args,target) {
    assert.equal(subclass,undefined,path);
    subclass = target;
    assert.notEqual(target,proxy,path);
    assert.equal(Object.getPrototypeOf(target),proxy,path);
    const proto = target.prototype;
    assert.notEqual(proto,Base.prototype,path);
    assert.equal(Object.getPrototypeOf(proto),Base.prototype,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(target,"prototype"),
      {value:proto,writable:false,enumerable:false,configurable:false},path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(proto,"constructor"),
      {value:target,writable:true,enumerable:false,configurable:true},path);
    result = Reflect.construct(fn,args,target);
    assert.equal(Object.getPrototypeOf(result),proto,path);
    assert.ok(result instanceof target && result instanceof Base,path);
    const peer = Reflect.construct(fn,args);
    assert.notEqual(result,peer,path);
    if (epoch) assert.equal(result.epochNanoseconds,peer.epochNanoseconds,path);
    else if (family === "Duration") {
      for (const key of ["years","months","weeks","days","hours","minutes","seconds",
        "milliseconds","microseconds","nanoseconds"]) assert.equal(result[key],peer[key],path);
    } else assert.equal(Reflect.apply(Base.prototype.equals,result,[peer]),true,path);
    return result;
  }});
  ctx.Temporal[family] = proxy;
  script.runInContext(ctx,{timeout:1000});
  assert.ok(result && subclass,path);
  const [value,ctor] = new Script("[instance,Custom"+family+"]").runInContext(ctx,{timeout:1000});
  assert.equal(value,result,path);
  assert.equal(ctor,subclass,path);
}

// This observer always gets an additional realm after the untouched run.
export function observeTarget({path},script,ctx) {
  const {family,subclass,epoch} = targetSite(path);
  if (subclass) derived(family,epoch,script,ctx,path);
  else throwsThrough(family,script,ctx,path);
}
