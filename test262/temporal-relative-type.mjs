import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";
import { calendarFields } from "./temporal-factory-defaults.mjs";
import { checkRelativeSample, relativeEnvironment } from "./temporal-relative-calendar.mjs";

const test = /^test\/built-ins\/Temporal\/Duration\/prototype\/(round|total)\/relativeto-wrong-type\.js$/;

export function relativeTypeSite(path) {
  const hit = test.exec(path);
  if (hit) return {method:hit[1],features:["BigInt","Symbol","Temporal"],profile:"temporalRelativeType"};
}

// Replay in a fresh realm. Record the difference between a late error
// without a relative date and a failure while converting the date itself.
// For prototype inputs the getter must throw with its original receiver.
export function observeRelativeType({path},script,ctx) {
  const {method} = relativeTypeSite(path);
  const env = relativeEnvironment(ctx), {D,P,Z,H,E,R,O} = env;
  const primitive = [undefined,null,true,"",1,1n];
  const round = method === "round", field = round ? "largestUnit" : "unit";
  const fields = calendarFields("ZonedDateTime");
  const errors = new Set(), bags = new Set();
  let receiver, expected, caught, index = 0, getters = 0;
  wrap(D.prototype,method,(fn,self,args)=>{
    assert.ok(expected && !caught && index < primitive.length+6,path);
    if (index === 0) receiver = self;
    assert.equal(self,receiver,path);
    assert.equal(Object.getPrototypeOf(self),D.prototype,path);
    assert.equal(self.toString(),"P1YT24H",path);
    assert.equal(args.length,1,path);
    const options = args[0];
    assert.equal(Object.getPrototypeOf(options),O,path);
    assert.ok(!bags.has(options),path);
    bags.add(options);
    assert.deepEqual(Reflect.ownKeys(options),[field,"relativeTo"],path);
    assert.equal(options[field],round ? "years" : "days",path);
    const value = options.relativeTo;
    if (index < primitive.length) assert.equal(value,primitive[index],path);
    else checkRelativeSample(value,index-primitive.length,env,path);
    const prototype = value === P.prototype || value === Z.prototype;
    const record = value !== null && (typeof value === "object" || typeof value === "function");
    const seen = [], log = [];
    let getterError;
    const relative = record ? new Proxy(value,{get(target,k) {
      log.push(k);
      try { return Reflect.get(target,k,target); }
      catch (e) {
        assert.ok(prototype && k === "day",path);
        getterError = e;
        getters++;
        throw e;
      }
    }}) : value;
    const proxy = new Proxy(options,{get(target,k,holder) {
      seen.push(k);
      return k === "relativeTo" ? relative : Reflect.get(target,k,holder);
    }});
    const reads = round ? ["largestUnit","relativeTo"] : ["relativeTo"];
    if (value === undefined) reads.push(...(round ?
      ["roundingIncrement","roundingMode","smallestUnit"] : ["unit"]));
    assert.equal(expected,typeof value === "string" || value === undefined ? R : E,path);
    try { Reflect.apply(fn,self,[proxy]); }
    catch (e) {
      assert.deepEqual(seen,reads,path);
      assert.deepEqual(log,prototype ? ["calendar","day"] : record ? fields : [],path);
      if (prototype) assert.equal(getterError,e,path);
      assert.equal(Object.getPrototypeOf(e),expected.prototype,path);
      assert.equal(e.constructor,expected,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      caught = e;
      index++;
      throw e;
    }
    assert.fail(path+" converted an invalid relativeTo");
  });
  wrap(H,"throws",(fn,self,args)=>{
    assert.equal(self,H,path);
    assert.ok(!expected && typeof args[1] === "function",path);
    assert.equal(args.length,3,path);
    assert.equal(typeof args[2],"string",path);
    expected = args[0];
    const result = Reflect.apply(fn,self,args);
    assert.ok(caught && errors.has(caught),path);
    expected = undefined;
    caught = undefined;
    return result;
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(index,primitive.length+6,path);
  assert.equal(getters,2,path);
  assert.equal(errors.size,index,path);
  assert.equal(bags.size,index,path);
}
