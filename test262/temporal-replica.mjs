import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Instant|ZonedDateTime|PlainDate|PlainDateTime|PlainTime|PlainYearMonth|PlainMonthDay)\/from\/argument-([a-z]+)\.js$/;

export function replicaSite(path) {
  const hit = pattern.exec(path);
  if (!hit || hit[1].toLowerCase() !== hit[2]) return;
  const family = hit[1];
  const helper = family.startsWith("Plain");
  return {family,helper,profile:helper ? "temporalReplicaHelper" : "temporalReplica",features:["Temporal"]};
}

const era = ["calendarId","era","calendarId","eraYear"];
const date = [...era,"year","month","monthCode","day"];
const time = ["hour","minute","second","millisecond","microsecond","nanosecond"];
const calendar = ["calendarId","original.calendarId"];
const reads = {
  Instant:["epochNanoseconds"],
  ZonedDateTime:["epochNanoseconds","timeZoneId","original.timeZoneId",...calendar],
  PlainDate:[...date,...calendar],
  PlainDateTime:[...date,...time,...calendar],
  PlainTime:time,
  PlainYearMonth:[...era,"year","month","monthCode","toString",...calendar],
  PlainMonthDay:["monthCode","day","toString",...calendar],
};
const globals = new Script("({T:Temporal,H:assert})");
const getHelpers = new Script("TemporalHelpers");

// Observe a separate replay after the ordinary Script. The factory must
// finish copying the branded input before either object has a public read.
export function observeReplica({path},script,ctx) {
  const {family,helper} = replicaSite(path);
  const {T,H} = globals.runInContext(ctx,{timeout:1000});
  const C = T[family], proto = C.prototype, log = [];
  let original, data, other, entered = false, checked = false, ended = false;
  T[family] = new Proxy(C,{construct(fn,args,target) {
    assert.equal(target,T[family],path);
    assert.equal(original,undefined,path);
    data = Array.from(args);
    original = Reflect.construct(fn,args,target);
    assert.equal(Object.getPrototypeOf(original),proto,path);
    return original;
  }});
  wrap(C,"from",(fn,self,args)=>{
    assert.equal(self,T[family],path);
    assert.equal(args.length,1,path);
    assert.ok(original && !other,path);
    assert.equal(args[0],original,path);
    other = Reflect.apply(fn,self,args);
    assert.notEqual(other,original,path);
    assert.equal(Object.getPrototypeOf(other),proto,path);
    assert.deepEqual(Reflect.ownKeys(other),[],path);
    return other;
  });
  const expect = key => {
    assert.ok(other && !ended,path);
    assert.equal(key,reads[family][log.length],path);
    log.push(key);
  };
  for (const [k,d] of Object.entries(Object.getOwnPropertyDescriptors(proto))) {
    if (typeof d.get !== "function") continue;
    const get = new Proxy(d.get,{apply(fn,self,args) {
      assert.ok(self === original || self === other,path);
      expect(self === original ? "original."+k : k);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,Reflect.apply(fn,original,[]),path);
      return result;
    }});
    Object.defineProperty(proto,k,{...d,get});
  }
  if (helper) {
    const A = getHelpers.runInContext(ctx,{timeout:1000});
    wrap(A,"assert"+family,(fn,self,args)=>{
      assert.equal(self,A,path);
      assert.ok(other && !entered && !checked,path);
      assert.equal(args[0],other,path);
      assert.equal(log.length,0,path);
      entered = true;
      const result = Reflect.apply(fn,self,args);
      checked = true;
      return result;
    });
    if (family === "PlainMonthDay" || family === "PlainYearMonth") {
      wrap(proto,"toString",(fn,self,args)=>{
        assert.ok(entered && !checked,path);
        assert.equal(self,other,path);
        assert.equal(args.length,1,path);
        assert.deepEqual(Reflect.ownKeys(args[0]),["calendarName"],path);
        assert.equal(args[0].calendarName,"always",path);
        expect("toString");
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,Reflect.apply(fn,original,args),path);
        const reference = family === "PlainMonthDay" ? Number(result.split("-")[0]) :
          Number(result.slice(1).split("-")[2].slice(0,2));
        assert.equal(reference,data[3],path);
        return result;
      });
    }
  }
  wrap(H,"notSameValue",(fn,self,args)=>{
    assert.equal(self,H,path);
    assert.equal(checked,helper,path);
    assert.ok(!ended && original && other,path);
    assert.equal(args[0],other,path);
    assert.equal(args[1],original,path);
    assert.deepEqual(log,reads[family],path);
    ended = true;
    return Reflect.apply(fn,self,args);
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(ended,true,path);
}
