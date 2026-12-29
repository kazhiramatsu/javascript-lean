import assert from "node:assert/strict";

const names = ["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const pattern = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/(since|until)\/largestunit-smallestunit-mismatch\.js$/;

export function unitOrderSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,method] = hit;
  const units = pluralUnits(family);
  return { family,method,units,profile:"temporalUnitOrder",features:["Temporal"] };
}

export function pluralUnits(family) {
  return family === "PlainYearMonth" ? names.slice(0,2)
    : family === "PlainDate" ? names.slice(0,4)
    : family === "Instant" || family === "PlainTime" ? names.slice(4) : names;
}

export function wrapUnitMethod(obj,name,apply) {
  const d = Object.getOwnPropertyDescriptor(obj,name);
  assert.equal(typeof d?.value,"function");
  Object.defineProperty(obj,name,{...d,value:new Proxy(d.value,{apply})});
}

// Trace a fresh realm after the original script. Every pair must fail
// only after the four Gets, in the same order as GetDifferenceSettings.
export function observeUnitOrder({path},script,ctx) {
  const { family,method,units } = unitOrderSite(path);
  const constructor = ctx.Temporal[family];
  const proto = constructor.prototype, bags = new Set(), errors = new Set();
  let receiver, operand, pending = false, seen = 0, outer = 1, inner = 0;
  wrapUnitMethod(ctx.assert,"throws",(target,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctx.RangeError,path);
    assert.equal(typeof args[1],"function",path);
    assert.equal(pending,false,path);
    pending = true;
    const result = Reflect.apply(target,self,args);
    assert.equal(pending,false,path);
    seen++;
    return result;
  });
  wrapUnitMethod(proto,method,(target,self,args)=>{
    assert.equal(pending,true,path);
    assert.equal(args.length,2,path);
    const [other,options] = args;
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.equal(Object.getPrototypeOf(other),proto,path);
    if (!receiver) {
      receiver = self;
      operand = other;
      assert.equal(constructor.compare(self,other),method === "since" ? 1 : -1,path);
    }
    assert.equal(receiver,self,path);
    assert.equal(operand,other,path);
    assert.equal(outer < units.length,true,path);
    assert.equal(Object.getPrototypeOf(options),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(options),["largestUnit","smallestUnit"],path);
    assert.ok(!bags.has(options),path);
    bags.add(options);
    assert.equal(options.largestUnit,units[outer],path);
    assert.equal(options.smallestUnit,units[inner],path);
    const reads = [];
    const logged = new Proxy(options,{get(obj,k,receiver) {
      reads.push(k);
      return Reflect.get(obj,k,receiver);
    }});
    try {
      Reflect.apply(target,self,[other,logged]);
    } catch (error) {
      assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
      assert.equal(error.constructor,ctx.RangeError,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      assert.deepEqual(reads,["largestUnit","roundingIncrement","roundingMode","smallestUnit"],path);
      if (++inner === outer) {
        inner = 0;
        outer++;
      }
      pending = false;
      throw error;
    }
    assert.fail(path);
  });
  script.runInContext(ctx,{timeout:1000});
  const pairs = units.length * (units.length - 1) / 2;
  assert.deepEqual([seen,bags.size,errors.size,outer,inner,pending],
    [pairs,pairs,pairs,units.length,0,false],path);
}
