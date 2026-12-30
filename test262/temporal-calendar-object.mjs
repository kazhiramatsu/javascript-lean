import assert from "node:assert/strict";
import { Script } from "node:vm";

const families = ["PlainDate","PlainDateTime","PlainMonthDay","PlainYearMonth","ZonedDateTime"];
const sites = new Map(["PlainDate","PlainDateTime","ZonedDateTime"].map(family=>[
  "test/built-ins/Temporal/"+family+"/prototype/withCalendar/calendar-temporal-object.js",
  {family,profile:"temporalCalendarObject",features:["Temporal"]},
]));
export const calendarObjectSite = path => sites.get(path);
const realm = new Script("({T:Temporal,O:Object,A:assert})");

export function observeCalendarObject({path},script,ctx) {
  const {family} = calendarObjectSite(path);
  const {T,O,A} = realm.runInContext(ctx,{timeout:1000});
  const proto = T[family].prototype;
  const read = Object.getOwnPropertyDescriptor(proto,"calendarId").get;
  const seen = new Set(), getters = [];
  let step = "define", index = 0, arg, reads = 0;
  function fresh(x) {
    assert.ok(!seen.has(x),path);
    seen.add(x);
  }
  O.defineProperty = new Proxy(O.defineProperty,{apply(fn,self,args) {
    assert.equal(step,"define",path);
    assert.equal(self,O,path);
    assert.equal(args.length,3,path);
    const [value,name,d] = args;
    assert.equal(Object.getPrototypeOf(value),T[families[index]].prototype,path);
    assert.equal(name,"calendar",path);
    assert.equal(Object.hasOwn(value,name),false,path);
    assert.deepEqual(Reflect.ownKeys(d),["get"],path);
    assert.equal(typeof d.get,"function",path);
    fresh(value);
    fresh(d.get);
    const get = new Proxy(d.get,{apply(target,receiver,values) {
      ++reads;
      return Reflect.apply(target,receiver,values);
    }});
    getters.push([value,get]);
    const out = Reflect.apply(fn,self,[value,name,{get}]);
    assert.equal(out,value,path);
    arg = value;
    step = "withCalendar";
    return out;
  }});
  proto.withCalendar = new Proxy(proto.withCalendar,{apply(fn,self,args) {
    assert.equal(step,"withCalendar",path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],arg,path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    fresh(self);
    const original = self.toString();
    const out = Reflect.apply(fn,self,args);
    fresh(out);
    assert.equal(Object.getPrototypeOf(out),proto,path);
    assert.equal(Reflect.apply(read,out,[]),"iso8601",path);
    assert.equal(self.toString(),original,path);
    assert.equal(out.toString(),original,path);
    step = "id";
    return out;
  }});
  A.sameValue = new Proxy(A.sameValue,{apply(fn,self,args) {
    assert.equal(step,"id",path);
    assert.equal(self,A,path);
    assert.equal(args[0],"iso8601",path);
    assert.equal(args[1],"iso8601",path);
    step = "compare";
    return Reflect.apply(fn,self,args);
  }});
  A.compareArray = new Proxy(A.compareArray,{apply(fn,self,args) {
    assert.equal(step,"compare",path);
    assert.equal(self,A,path);
    for (const xs of [args[0],args[1]]) {
      assert.ok(Array.isArray(xs),path);
      assert.equal(xs.length,0,path);
      fresh(xs);
    }
    assert.equal(reads,0,path);
    step = ++index === families.length ? "done" : "define";
    return Reflect.apply(fn,self,args);
  }});
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.deepEqual([step,index,reads],["done",5,0],path);
  for (const [value,get] of getters)
    assert.deepEqual(Object.getOwnPropertyDescriptor(value,"calendar"),{
      get,set:undefined,enumerable:false,configurable:false,
    },path);
}
