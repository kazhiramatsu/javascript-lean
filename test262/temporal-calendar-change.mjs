import assert from "node:assert/strict";
import { Script } from "node:vm";

const sites = new Map();
for (const family of ["PlainDate","PlainDateTime","ZonedDateTime"]) {
  const base = "test/built-ins/Temporal/"+family+"/prototype/withCalendar/";
  sites.set(base+"missing-argument.js",{family,features:["Temporal"],profile:"temporalCalendarChange"});
  if (family !== "ZonedDateTime")
    sites.set(base+"basic.js",{family,features:["Temporal"],profile:"temporalCalendarChangeHelper"});
}
export const calendarChangeSite = path => sites.get(path);
const realm = new Script("({T:Temporal,A:assert,E:TypeError})");

export function observeCalendarChange({path},script,ctx) {
  const {T,A,E} = realm.runInContext(ctx,{timeout:1000});
  const {family,profile} = calendarChangeSite(path);
  const positive = profile === "temporalCalendarChangeHelper";
  const proto = T[family].prototype;
  const getter = Object.getOwnPropertyDescriptor(proto,"calendarId").get;
  const faults = new Set(), arrows = new Set();
  let active, receiver, returned, marked, called = 0, checked = 0;
  proto.withCalendar = new Proxy(proto.withCalendar,{apply(fn,self,args) {
    assert.equal(Object.getPrototypeOf(self),proto,path);
    if (!receiver) receiver = self;
    assert.equal(receiver,self,path);
    const original = self.toString();
    const index = called++;
    if (positive) {
      assert.deepEqual(Array.from(args),["iso8601"],path);
      returned = Reflect.apply(fn,self,args);
      assert.notEqual(returned,self,path);
      assert.equal(Object.getPrototypeOf(returned),proto,path);
      assert.equal(Reflect.apply(getter,returned,[]),"iso8601",path);
      assert.equal(returned.toString(),original,path);
      assert.equal(self.toString(),original,path);
      return returned;
    }
    assert.ok(active && !marked,path);
    assert.deepEqual(Array.from(args),index === 0 ? [] : [undefined],path);
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      assert.equal(error.constructor,E,path);
      assert.equal(Object.getPrototypeOf(error),E.prototype,path);
      assert.ok(!faults.has(error),path);
      assert.equal(self.toString(),original,path);
      faults.add(error);
      marked = error;
      throw error;
    }
    assert.fail(path);
  }});
  if (positive) {
    const helpers = new Script("TemporalHelpers").runInContext(ctx,{timeout:1000});
    const key = "assert"+family;
    helpers[key] = new Proxy(helpers[key],{apply(fn,self,args) {
      assert.ok(returned,path);
      assert.equal(args[0],returned,path);
      ++checked;
      return Reflect.apply(fn,self,args);
    }});
  } else {
    A.throws = new Proxy(A.throws,{apply(fn,self,args) {
      assert.equal(self,A,path);
      assert.equal(args[0],E,path);
      assert.equal(typeof args[1],"function",path);
      assert.ok(!active && !arrows.has(args[1]),path);
      active = args[1];
      arrows.add(active);
      const result = Reflect.apply(fn,self,args);
      assert.ok(marked,path);
      active = marked = undefined;
      return result;
    }});
  }
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.deepEqual([called,checked,arrows.size,faults.size],
    positive ? [1,1,0,0] : [2,0,2,2],path);
}
