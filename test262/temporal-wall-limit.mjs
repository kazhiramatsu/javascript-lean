import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const base = "test/intl402/Temporal/";
const suffix = "-string-dst-gap-out-of-range.js";
const modes = ["compatible","earlier","later","reject"];

export function wallLimitSite(path) {
  if (!path.startsWith(base) || !path.endsWith(suffix)) return;
  const [family,...rest] = path.slice(base.length,-suffix.length).split("/");
  const form = rest.pop(), method = rest.pop();
  const duration = family === "Duration";
  if (duration ? form !== "relativeto" : family !== "ZonedDateTime" || form !== "argument") return;
  const member = (duration ? ["round","total"] : ["equals","since","until"]).includes(method);
  if (member ? rest.length !== 1 || rest[0] !== "prototype" :
      rest.length || !(method === "compare" || (!duration && method === "from"))) return;
  return {family,method,duration,member,profile:"temporalWallLimit",features:["Temporal"]};
}

const intrinsics = new Script("({T:Temporal,H:assert,R:RangeError,O:Object.prototype})");
const wall = "+275760-10-05T02:30[Australia/Sydney]";
const ignored = "+275760-10-05T02:30+10:00[Australia/Sydney]";

// The original source has already run without instrumentation. Here we
// check the arguments, every options read before failure, the error realm,
// and that assert.throws catches the very exception thrown by the method.
export function observeWallLimit({path},script,ctx) {
  const {family,method,duration,member} = wallLimitSite(path);
  const {T,H,R,O} = intrinsics.runInContext(ctx,{timeout:1000});
  const C = T[family], proto = C.prototype;
  const count = duration || member ? 1 : method === "compare" ? 2 : 5;
  const bags = new Set(), errors = new Set();
  let inside = false, caught, previous, calls = 0;
  function instance(x,years) {
    assert.equal(Object.getPrototypeOf(x),proto,path);
    if (duration) {
      assert.equal(x.years,years,path);
      assert.equal(x.toString(),"P"+years+"Y",path);
    } else {
      assert.equal(x.epochNanoseconds,0n,path);
      assert.equal(x.timeZoneId,"UTC",path);
      assert.equal(x.calendarId,"iso8601",path);
    }
  }
  wrap(member ? proto : C,method,(fn,self,args)=>{
    assert.ok(inside && !caught && calls < count,path);
    if (member) instance(self,1);
    else assert.equal(self,C,path);
    let data, expected = [];
    if (duration) {
      assert.equal(args.length,member ? 1 : 3,path);
      if (!member) {
        instance(args[0],1);
        instance(args[1],2);
        assert.notEqual(args[0],args[1],path);
      }
      const unit = method === "round" ? "largestUnit" : "unit";
      data = member ? {[unit]:"years",relativeTo:wall} : {relativeTo:wall};
      expected = method === "round" ? ["largestUnit","relativeTo"] : ["relativeTo"];
    } else if (method === "from") {
      assert.equal(args.length,2,path);
      assert.equal(args[0],calls === modes.length ? ignored : wall,path);
      data = calls === modes.length ? {offset:"ignore"} : {disambiguation:modes[calls]};
      expected = ["disambiguation","offset","overflow"];
    } else if (member) {
      assert.equal(args.length,1,path);
      assert.equal(args[0],wall,path);
    } else {
      assert.equal(args.length,2,path);
      assert.equal(args[calls],wall,path);
      instance(args[1-calls]);
      if (calls === 0) previous = args[1];
      else assert.equal(args[0],previous,path);
    }
    const reads = [];
    if (data) {
      const bag = args.at(-1);
      assert.equal(Object.getPrototypeOf(bag),O,path);
      assert.ok(!bags.has(bag),path);
      bags.add(bag);
      assert.deepEqual(Reflect.ownKeys(bag),Object.keys(data),path);
      for (const [k,v] of Object.entries(data)) {
        assert.equal(Object.getOwnPropertyDescriptor(bag,k)?.value,v,path);
      }
      args[args.length-1] = new Proxy(bag,{get(target,k,receiver) {
        reads.push(k);
        return Reflect.get(target,k,receiver);
      }});
    }
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      assert.deepEqual(reads,expected,path);
      assert.equal(Object.getPrototypeOf(error),R.prototype,path);
      assert.equal(error.constructor,R,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      caught = error;
      calls++;
      throw error;
    }
    assert.fail(path+" did not reject an out-of-range date");
  });
  wrap(H,"throws",(fn,self,args)=>{
    assert.equal(self,H,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],R,path);
    assert.ok(!inside && typeof args[1] === "function",path);
    assert.equal(typeof args[2],"string",path);
    if (method === "from" && calls < modes.length)
      assert.ok(args[2].includes("disambiguation: "+modes[calls]),path);
    inside = true;
    const result = Reflect.apply(fn,self,args);
    assert.ok(caught && errors.has(caught),path);
    inside = false;
    caught = undefined;
    return result;
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(calls,count,path);
  assert.equal(errors.size,count,path);
  assert.equal(bags.size,duration || method === "from" ? count : 0,path);
}
