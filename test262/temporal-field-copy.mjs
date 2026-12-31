import assert from "node:assert/strict";
import { Script } from "node:vm";

const sites = new Map();
function register(family, name, calls, initial = false) {
  const path = "test/built-ins/Temporal/" + family + "/prototype/with/" + name + ".js";
  const profile = family === "ZonedDateTime" ? "temporalFieldCopy" : "temporalFieldCopyHelper";
  sites.set(path, {profile, family, name, calls, initial, features:["Temporal"]});
}
for (const family of ["PlainDate","PlainDateTime","PlainTime","PlainYearMonth","PlainMonthDay","Duration","ZonedDateTime"])
  register(family,"copy-properties-not-undefined",1);
register("PlainDate","plural-units-ignored",1);
register("PlainDate","time-units-ignored",4);
register("PlainDateTime","basic",11);
register("PlainDateTime","options-empty",2);
register("PlainTime","basic",8,true);

export const fieldCopySite = path => sites.get(path);

const realm = new Script("({T:Temporal,A:assert,O:Object,P:typeof TemporalHelpers==='undefined'?null:TemporalHelpers})");
const date = ["year","month","day"];
const time = ["hour","minute","second","millisecond","microsecond","nanosecond"];
const stamp = [...date,...time];
const fields = {
  PlainDate:date, PlainDateTime:stamp, ZonedDateTime:stamp, PlainTime:time,
  PlainMonthDay:["monthCode","day"], PlainYearMonth:["year","month"],
  Duration:["years","months","weeks","days",...time.map(k => k+"s")]
};

// The unmodified source runs first in the ordinary observer. In a fresh
// realm check object identity, property presence and the fields of each
// successor independently of the values given to the harness.
export function observeFieldCopy({path},script,ctx) {
  const {family,name,calls,initial} = fieldCopySite(path);
  const {T,A,O,P} = realm.runInContext(ctx,{timeout:1000});
  const proto = T[family].prototype;
  const keys = fields[family];
  const getters = keys.map(k => O.getOwnPropertyDescriptor(proto,k).get);
  const read = x => getters.map(get => Reflect.apply(get,x,[]));
  const results = new Set(), bags = new Set(), probes = [];
  let source, original, last, checked = 0;
  function remember(obj) {
    if (!source) { source = obj; original = read(source); }
    assert.equal(obj,source,path);
    assert.deepEqual(read(obj),original,path);
    assert.equal(O.getPrototypeOf(obj),proto,path);
  }

  proto.with = new Proxy(proto.with,{apply(fn,self,args) {
    remember(self);
    const [bag,options] = args;
    assert.equal(O.getPrototypeOf(bag),O.prototype,path);
    assert.ok(!bags.has(bag),path);
    bags.add(bag);
    const supplied = O.getOwnPropertyNames(bag);
    if (name === "copy-properties-not-undefined") {
      assert.equal(supplied.filter(k => bag[k] === undefined).length,1,path);
    }
    if (name === "options-empty") {
      assert.equal(args.length,2,path);
      assert.equal(typeof options,results.size ? "function" : "object",path);
      assert.equal(O.keys(options).length,0,path);
    } else assert.equal(args.length,1,path);

    const result = Reflect.apply(fn,self,args);
    assert.notEqual(result,self,path);
    assert.equal(O.getPrototypeOf(result),proto,path);
    assert.ok(!results.has(result),path);
    results.add(result);
    remember(self);
    const expected = keys.map((k,i) => {
      if (k === "month" && bag.monthCode !== undefined) return Number(bag.monthCode.slice(1));
      if (k === "day" && name === "options-empty") return Math.min(bag.day,self.daysInMonth);
      return bag[k] === undefined ? original[i] : bag[k];
    });
    assert.deepEqual(read(result),expected,path);
    last = result;
    return result;
  }});
  if (family === "ZonedDateTime") {
    for (const [i,k] of keys.entries()) {
      const d = O.getOwnPropertyDescriptor(proto,k);
      O.defineProperty(proto,k,{...d,get:new Proxy(getters[i],{apply(fn,self,args) {
        assert.equal(self,last,path);
        const value = Reflect.apply(fn,self,args);
        probes.push([k,value]);
        return value;
      }})});
    }
    A.sameValue = new Proxy(A.sameValue,{apply(fn,self,args) {
      assert.equal(probes.length,checked+1,path);
      assert.deepEqual(probes[checked],[keys[checked],args[0]],path);
      checked++;
      return Reflect.apply(fn,self,args);
    }});
  } else {
    const key = "assert"+family;
    P[key] = new Proxy(P[key],{apply(fn,self,args) {
      if (initial && !checked) remember(args[0]);
      else {
        assert.equal(args[0],last,path);
        assert.equal(results.size,checked+1-Number(initial),path);
      }
      checked++;
      return Reflect.apply(fn,self,args);
    }});
  }
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.equal(results.size,calls,path);
  assert.equal(checked,family === "ZonedDateTime" ? keys.length : calls+Number(initial),path);
  assert.deepEqual(read(source),original,path);
}
