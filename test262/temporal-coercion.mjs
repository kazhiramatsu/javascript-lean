import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pluralUnits, wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|ZonedDateTime)\/prototype\/(since|until)\/roundingincrement-wrong-type\.js$/;

export function coercionSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,method] = hit;
  return { family,method,profile:"temporalCoercion",features:["Temporal"],
    compareFirst:family === "PlainDate" || family === "PlainYearMonth" };
}

// Replay the real helper in a second realm. Record option Get order at
// the point of conversion and the two access events on the observer.
export function observeCoercion({path},script,ctx) {
  return observeIncrement(path,script,ctx,coercionSite(path));
}

export function observeIncrement(path,script,ctx,{family,method}) {
  const round = method === "round";
  const helper = new Script("TemporalHelpers").runInContext(ctx,{timeout:1000});
  const ctor = ctx.Temporal[family], proto = ctor.prototype;
  const prefix = !round ? ["largestUnit"] : family === "Duration" ? ["largestUnit","relativeTo"] : [];
  const all = [...prefix,"roundingIncrement","roundingMode","smallestUnit"];
  const split = prefix.length+1;
  const returned = round ? family : "Duration";
  const outcomes = ["RangeError",null,"RangeError","TypeError","TypeError","RangeError",null];
  const events = ["get roundingIncrement.valueOf","call roundingIncrement.valueOf"];
  const names = pluralUnits("PlainDateTime"), errors = new Set(), objects = new Set();
  const options = new Set(), described = [];
  let invoked = 0, step = 0, compared = 0, first, second, result, observer, log;
  wrap(helper,"checkRoundingIncrementOptionWrongType",(target,self,args)=>{
    assert.equal(self,helper,path);
    assert.equal(++invoked,1,path);
    assert.equal(args.length,3,path);
    assert.ok(args.every(fn=>typeof fn === "function"),path);
    return Reflect.apply(target,self,args);
  });
  wrap(helper,"toPrimitiveObserver",(target,self,args)=>{
    assert.equal(self,helper,path);
    assert.equal(step,6,path);
    assert.equal(args.length,3,path);
    assert.equal(args[1],2,path);
    assert.equal(args[2],"roundingIncrement",path);
    log = args[0];
    assert.deepEqual(Array.from(log),[],path);
    observer = Reflect.apply(target,self,args);
    return observer;
  });
  wrap(proto,method,(target,self,args)=>{
    const k = step++;
    assert.equal(invoked,1,path);
    assert.equal(args.length,round ? 1 : 2,path);
    const other = round ? undefined : args[0], bag = args.at(-1);
    if (k === 0) {
      first = self;
      second = other;
      assert.equal(Object.getPrototypeOf(first),proto,path);
      if (!round) {
        assert.equal(Object.getPrototypeOf(second),proto,path);
        assert.equal(ctor.compare(first,second),method === "since" ? 1 : -1,path);
      }
    }
    assert.equal(self,first,path);
    assert.equal(other,second,path);
    assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(bag),round ? ["smallestUnit","roundingIncrement"] : ["roundingIncrement"],path);
    if (round) assert.equal(bag.smallestUnit,"second",path);
    assert.ok(!options.has(bag),path);
    options.add(bag);
    const n = bag.roundingIncrement;
    if (k === 3) assert.equal(typeof n,"symbol",path);
    else if (k === 5) {
      assert.equal(Object.getPrototypeOf(n),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(n),[],path);
    } else assert.equal(n,[null,true,false,,2n,,observer][k],path);
    const reads = [];
    const proxy = new Proxy(bag,{get(o,key,recv) {
      if (k === 6) assert.deepEqual(Array.from(log),reads.length < split ? [] : events,path);
      reads.push(key);
      return Reflect.get(o,key,recv);
    }});
    let value, failure;
    try { value = Reflect.apply(target,self,round ? [proxy] : [other,proxy]); } catch (e) { failure = e; }
    const expected = outcomes[k];
    assert.deepEqual(reads,expected ? all.slice(0,split) : all,path);
    if (expected) {
      assert.equal(Object.getPrototypeOf(failure),ctx[expected].prototype,path);
      assert.ok(!errors.has(failure),path);
      errors.add(failure);
      throw failure;
    }
    if (failure) throw failure;
    assert.equal(Object.getPrototypeOf(value),ctx.Temporal[returned].prototype,path);
    assert.notEqual(value,self,path);
    assert.notEqual(value,other,path);
    assert.ok(!objects.has(value),path);
    objects.add(value);
    result = value;
    return value;
  });
  if (returned === "Duration") wrap(helper,"assertDuration",(target,self,args)=>{
    assert.equal(self,helper,path);
    assert.equal(args[0],result,path);
    assert.equal(args.length,12,path);
    for (const [i,k] of names.entries()) assert.equal(result[k],args[i+1],path);
    described.push([step,args[11]]);
    return Reflect.apply(target,self,args);
  });
  else if (returned === "PlainTime" || returned === "PlainDateTime") {
    const clock = ["hour","minute","second","millisecond","microsecond","nanosecond"];
    const fields = returned === "PlainTime" ? clock : ["year","month","monthCode","day",...clock];
    wrap(helper,"assert"+returned,(target,self,args)=>{
      assert.equal(self,helper,path);
      assert.equal(args[0],result,path);
      assert.equal(args.length,fields.length+2,path);
      for (const [i,k] of fields.entries()) assert.equal(result[k],args[i+1],path);
      described.push([step,args.at(-1)]);
      return Reflect.apply(target,self,args);
    });
  } else {
    wrap(ctx.assert,"sameValue",(target,self,args)=>{
      if (typeof args[0] === "bigint") {
        assert.equal(self,ctx.assert,path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],result.epochNanoseconds,path);
        assert.equal(args[1],args[0],path);
        described.push([step,args[2]]);
      }
      return Reflect.apply(target,self,args);
    });
  }
  wrap(ctx.assert,"compareArray",(target,self,args)=>{
    assert.equal(++compared,1,path);
    assert.equal(step,7,path);
    assert.equal(args[0],log,path);
    assert.deepEqual(Array.from(log),events,path);
    assert.deepEqual(Array.from(args[1]),events,path);
    return Reflect.apply(target,self,args);
  });
  script.runInContext(ctx,{timeout:1000});
  assert.deepEqual([invoked,step,compared,options.size,objects.size,errors.size],[1,7,1,7,2,5],path);
  assert.deepEqual(described,[[2,"true"],[7,"object with valueOf"]],path);
}
