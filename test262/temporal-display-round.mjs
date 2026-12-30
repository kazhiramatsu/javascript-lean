import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(Instant|PlainDateTime|PlainTime|ZonedDateTime)\/prototype\/toString\/([\w-]+)\.js$/;
export function displayRoundSite(path) {
  const match = shape.exec(path);
  if (!match) return;
  const [,family,file] = match;
  const cross = file === "rounding-cross-midnight";
  const direction = file === "rounding-direction" && family !== "PlainTime";
  const edge = file === "rounding-edge-of-range" && family === "PlainDateTime";
  const negative = ["Instant","ZonedDateTime"].includes(family) &&
    file === "negative-" + family.toLowerCase() + "-rounding";
  if (cross || direction || edge || negative) {
    const modes = cross ? ["ceil","halfExpand"] : edge ? [undefined,"halfExpand"] :
      direction ? ["floor","trunc","ceil","halfExpand"] :
      ["halfCeil","halfFloor","halfExpand","halfTrunc","halfEven","ceil","floor","expand","trunc"];
    return {profile:"temporalDisplayRound",features:["Temporal"],family,modes,cross,edge,negative};
  }
}

export function observeDisplayRound({path},script,ctx) {
  const {family,modes,cross,edge,negative} = displayRoundSite(path);
  const lookup = expr => new Script(expr).runInContext(ctx,{timeout:1000});
  const {Temporal:T,assert:A,RangeError:R,Object:O} = lookup("({Temporal,assert,RangeError,Object})");
  const proto = T[family].prototype;
  const receivers = [], bags = new Set(), errors = new Set();
  let calls=0, checks=0, pending;
  T[family] = new Proxy(T[family],{
    construct(fn,args,target) {
      assert.equal(calls,checks,path);
      assert.equal(receivers.length,calls,path);
      const obj = Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(obj),proto,path);
      assert.ok(!receivers.includes(obj),path);
      receivers.push(obj);
      return obj;
    },
  });
  proto.toString = new Proxy(proto.toString,{
    apply(fn,self,args) {
      const i = calls++;
      assert.ok(i<modes.length,path);
      assert.equal(i,checks,path);
      assert.equal(self,receivers[edge ? i : 0],path);
      assert.equal(args.length,1,path);
      const [bag]=args;
      assert.ok(!bags.has(bag),path);
      bags.add(bag);
      assert.equal(Object.getPrototypeOf(bag),O.prototype,path);
      const name=cross?"fractionalSecondDigits":"smallestUnit";
      assert.deepEqual(Reflect.ownKeys(bag),modes[i]===undefined?[name]:[name,"roundingMode"],path);
      assert.equal(bag[name],cross?8:negative?"millisecond":"second",path);
      assert.equal(bag.roundingMode,modes[i],path);
      if (!edge) {
        pending=Reflect.apply(fn,self,args);
        assert.equal(typeof pending,"string",path);
        return pending;
      }
      let error;
      try { Reflect.apply(fn,self,args); } catch (e) { error=e; }
      assert.ok(error instanceof R && error.constructor===R && !errors.has(error),path);
      errors.add(error);
      throw error;
    },
  });
  const which=edge?"throws":"sameValue";
  A[which]=new Proxy(A[which],{
    apply(fn,self,args) {
      assert.equal(args.length,cross?2:3,path);
      if (edge) {
        assert.equal(args[0],R,path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(calls,checks,path);
      } else {
        assert.equal(typeof pending,"string",path);
        assert.equal(args[0],pending,path);
        assert.equal(args[1],pending,path);
        pending=undefined;
      }
      if (!cross) assert.equal(typeof args[2],"string",path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(++checks,calls,path);
      return result;
    },
  });
  assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
  assert.deepEqual([calls,checks,bags.size,errors.size,receivers.length],
    [modes.length,modes.length,modes.length,edge?2:0,edge?2:1],path);
  const ids=edge?["start","end"]:cross?[family[0].toLowerCase()+family.slice(1)]:["instance"];
  ids.forEach((id,k)=>assert.equal(lookup(id),receivers[k],path));
}
