import assert from "node:assert/strict";
import { Script } from "node:vm";

const sites = new Map();
function add(family, file, calls = 1) {
  const path = "test/built-ins/Temporal/" + family + "/prototype/with/" + file + ".js";
  sites.set(path,{profile:"temporalPartial",features:["Temporal"],family,calls});
}
add("PlainDate","plaindatelike-invalid",24);
add("PlainYearMonth","yearmonthlike-invalid",21);
add("PlainMonthDay","monthdaylike-invalid",21);
add("PlainTime","plaintimelike-invalid",21);
add("PlainTime","argument-not-object",12);
add("PlainDateTime","argument-not-object",8);
add("PlainDateTime","string-throws",5);
add("PlainDateTime","calendar-throws");
add("PlainDateTime","timezone-throws");
add("PlainYearMonth","argument-calendar-field");
add("PlainYearMonth","argument-timezone-field");
add("PlainYearMonth","argument-missing-fields",2);
add("ZonedDateTime","object-must-contain-at-least-one-property",2);
add("ZonedDateTime","throws-if-calendar-name-included");
add("ZonedDateTime","throws-if-timezone-included");
add("ZonedDateTime","throws-on-string",4);
add("ZonedDateTime","throws-on-temporal-object-with-calendar",5);
add("ZonedDateTime","throws-on-temporal-object-with-time-zone");
export const partialSite = path => sites.get(path);

const realm = new Script("({T:Temporal,A:assert,E:TypeError,O:Object,L:Array})");
const date = ["day","month","monthCode","year"];
const time = ["hour","microsecond","millisecond","minute","nanosecond","second"];
const fields = {
  PlainDate:date, PlainMonthDay:date, PlainYearMonth:date.slice(1), PlainTime:time,
  PlainDateTime:[...date,...time].sort(), ZonedDateTime:[...date,...time,"offset"].sort(),
};

export function observePartial({path},script,ctx) {
  const {family,calls} = partialSite(path);
  const {T,A,E,O,L} = realm.runInContext(ctx,{timeout:1000});
  const proto = T[family].prototype, failures = new Set(), arrows = new Set();
  const branded = new Set(Object.keys(fields).map(k => T[k].prototype));
  let target, original, active, thrown;
  proto.with = new Proxy(proto.with,{apply(fn,self,args) {
    assert.ok(active && !thrown,path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    if (!target) {
      target = self;
      original = self.toString();
    }
    assert.equal(target,self,path);
    assert.equal(args.length,1,path);
    const x = args[0], trace = [], expected = [];
    if (x !== null && typeof x === "object") {
      const p = Object.getPrototypeOf(x);
      if (p === O.prototype || p === L.prototype) {
        expected.push("calendar");
        if (x.calendar === undefined) {
          expected.push("timeZone");
          if (x.timeZone === undefined) expected.push(...fields[family]);
        }
        args[0] = new Proxy(x,{get(obj,k,receiver) {
          trace.push(k);
          return Reflect.get(obj,k,receiver);
        }});
      } else assert.ok(branded.has(p),path);
    }
    try {
      Reflect.apply(fn,self,args);
    } catch (error) {
      assert.deepEqual(trace,expected,path);
      assert.equal(self.toString(),original,path);
      assert.equal(Object.getPrototypeOf(error),E.prototype,path);
      assert.equal(error.constructor,E,path);
      assert.ok(!failures.has(error),path);
      failures.add(error);
      thrown = error;
      throw error;
    }
    assert.fail(path);
  }});
  A.throws = new Proxy(A.throws,{apply(fn,self,args) {
    assert.equal(self,A,path);
    assert.equal(active,undefined,path);
    assert.equal(args[0],E,path);
    assert.equal(typeof args[1],"function",path);
    assert.ok(!arrows.has(args[1]),path);
    if (args.length === 3) assert.equal(typeof args[2],"string",path);
    active = args[1];
    arrows.add(active);
    const result = Reflect.apply(fn,self,args);
    assert.ok(thrown,path);
    active = thrown = undefined;
    return result;
  }});
  assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
  assert.deepEqual([arrows.size,failures.size,active,thrown],[calls,calls,undefined,undefined],path);
}
