// Repeat the unmodified Script in a fresh realm with a transparent
// method wrapper. Account for every read and invocation in the pinned
// helper, including the paths that must stop before the next option.
import assert from "node:assert/strict";
import { Script } from "node:vm";

const pathShape = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainDate|PlainTime|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/prototype\/(round|since|until|toString|total|add|subtract|with|toZonedDateTime)\/(roundingmode|smallestunit|largestunit|unit|calendarname|offset|timezonename|overflow|disambiguation)-wrong-type\.js$/;
const initial = new Script("({Temporal, Object, RangeError, TypeError})");
const timeout = { timeout:1000 };

export function stringOptionPath(path) {
  const [,type,op,field] = pathShape.exec(path) ?? [];
  return !!type && optionOrder(type,op).includes(fields[field]);
}

const fields = {
  roundingmode:"roundingMode",smallestunit:"smallestUnit",largestunit:"largestUnit",
  disambiguation:"disambiguation",overflow:"overflow",unit:"unit",calendarname:"calendarName",offset:"offset",timezonename:"timeZoneName",
};

function optionOrder(type,op) {
  const plainCalendar = ["PlainDate","PlainYearMonth","PlainMonthDay"].includes(type);
  const tail = ["roundingMode","smallestUnit"];
  if (op === "toZonedDateTime") return type === "PlainDateTime" ? ["disambiguation"] : [];
  if (op === "with") {
    if (type === "ZonedDateTime") return ["disambiguation","offset","overflow"];
    return ["Instant","Duration"].includes(type) ? [] : ["overflow"];
  }
  if (op === "add" || op === "subtract") {
    return ["PlainDate","PlainYearMonth","PlainDateTime","ZonedDateTime"].includes(type) ? ["overflow"] : [];
  }
  if (op === "total") return type === "Duration" ? ["relativeTo","unit"] : [];
  if (op === "round") {
    if (plainCalendar) return [];
    const prefix = type === "Duration" ? ["largestUnit","relativeTo"] : [];
    return [...prefix,"roundingIncrement",...tail];
  }
  if (op !== "toString") return ["Duration","PlainMonthDay"].includes(type)
    ? [] : ["largestUnit","roundingIncrement",...tail];
  if (plainCalendar) return ["calendarName"];
  const zoned = type === "ZonedDateTime";
  return [
    ...(zoned || type === "PlainDateTime" ? ["calendarName"] : []),
    "fractionalSecondDigits", ...(zoned ? ["offset"] : []), ...tail,
    ...(zoned ? ["timeZoneName"] : type === "Instant" ? ["timeZone"] : []),
  ];
}

function recordKeys(type) {
  const time = ["hour","microsecond","millisecond","minute","nanosecond","second"];
  const date = ["month","monthCode","year"];
  const keys = type === "PlainTime" ? time
    : type === "PlainYearMonth" ? date
    : ["PlainDate","PlainMonthDay"].includes(type) ? ["day",...date]
    : [...time,...date,"day",...(type === "ZonedDateTime" ? ["offset"] : [])].sort();
  return ["calendar","timeZone",...keys];
}

function traceConversion(input,log,path) {
  const proxy = new Proxy(input,{
    get(target,key,receiver) {
      assert.equal(proxy,receiver,path);
      log.push(typeof key === "symbol" ? key : "get " + key);
      const value = Reflect.get(target,key,receiver);
      if (typeof value !== "function") return value;
      return new Proxy(value,{
        apply(fn,self,args) {
          assert.equal(self,proxy,path);
          assert.equal(args.length,0,path);
          log.push("call " + key);
          return Reflect.apply(fn,self,args);
        },
      });
    },
  });
  return proxy;
}

export function observeStringOption(row,script,ctx) {
  const {path} = row;
  const [,type,op,option] = pathShape.exec(path);
  const field = fields[option];
  const {Temporal:T,Object:Obj,RangeError:Range,TypeError:Type} = initial.runInContext(ctx,timeout);
  const proto = T[type].prototype;
  const difference = op === "since" || op === "until";
  const pair = difference || op === "add" || op === "subtract";
  const update = op === "with", zone = op === "toZonedDateTime";
  const records = new Set();
  const before = update ? recordKeys(type).map(k => "field " + k) : [];
  const keys = optionOrder(type,op);
  assert.ok(keys.includes(field),path);
  const samples = [null,true,false,Symbol(),2,2n,{},{}];
  const bags = new Set(), errors = new Set();
  let receiver, other, first, index = 0;
  proto[op] = new Proxy(proto[op],{
    apply(native,self,args) {
      const n = index++;
      assert.ok(n < samples.length,path);
      assert.equal(args.length,pair || update || zone ? 2 : 1,path);
      if (!n) {
        receiver = self;
        assert.equal(Object.getPrototypeOf(self),proto,path);
        if (pair) {
          other = args[0];
          assert.notEqual(self,other,path);
          assert.equal(Object.getPrototypeOf(other),difference ? proto : T.Duration.prototype,path);
        }
      }
      assert.equal(self,receiver,path);
      if (pair) assert.equal(args[0],other,path);
      if (zone) assert.equal(args[0],"UTC",path);
      const bag = args.at(-1);
      assert.equal(Object.getPrototypeOf(bag),Obj.prototype,path);
      assert.ok(!bags.has(bag),path);
      bags.add(bag);
      assert.deepEqual(Reflect.ownKeys(bag),field === "roundingMode" ? ["smallestUnit",field] : [field],path);
      const value = bag[field];
      if (n === 3) assert.equal(typeof value,"symbol",path);
      else if (n < 6) assert.equal(value,samples[n],path);
      else {
        assert.equal(Object.getPrototypeOf(value),Obj.prototype,path);
        assert.deepEqual(Reflect.ownKeys(value),n === 6 ? [] : ["valueOf","toString"],path);
      }
      const log = [];
      if (update) {
        const record = args[0];
        assert.equal(Object.getPrototypeOf(record),Obj.prototype,path);
        assert.ok(!records.has(record),path);
        records.add(record);
        const keys = Reflect.ownKeys(record);
        assert.equal(keys.length,1,path);
        const [name] = keys;
        const descriptor = Object.getOwnPropertyDescriptor(record,name);
        assert.ok(Number.isSafeInteger(descriptor.value),path);
        if (!n) first = [name,descriptor.value];
        assert.deepEqual([name,descriptor.value],first,path);
        args[0] = new Proxy(record,{
          get(target,key,recv) {
            log.push("field " + key);
            return Reflect.get(target,key,recv);
          },
        });
      }
      args[args.length-1] = new Proxy(bag,{
        get(target,key,recv) {
          log.push(key);
          const v = Reflect.get(target,key,recv);
          return key === field && n >= 6 ? traceConversion(v,log,path) : v;
        },
      });
      const expected = before.concat(keys.slice(0,keys.indexOf(field)+1));
      if (n >= 6) expected.push(Symbol.toPrimitive,"get toString","call toString");
      if (n === 6) expected.push(Symbol.toStringTag);
      if (n === 7) {
        expected.push(...keys.slice(keys.indexOf(field)+1));
        const result = Reflect.apply(native,self,args);
        assert.deepEqual(log,expected,path);
        if (op === "toString") assert.equal(typeof result,"string",path);
        else if (op === "total") assert.equal(typeof result,"number",path);
        else {
          assert.notEqual(result,receiver,path);
          assert.notEqual(result,other,path);
          const expectedProto = difference ? T.Duration.prototype : zone ? T.ZonedDateTime.prototype : proto;
          assert.equal(Object.getPrototypeOf(result),expectedProto,path);
        }
        return result;
      }
      try {
        Reflect.apply(native,self,args);
      } catch (err) {
        assert.deepEqual(log,expected,path);
        assert.equal(err.constructor,n === 3 ? Type : Range,path);
        assert.ok(!errors.has(err),path);
        errors.add(err);
        throw err;
      }
      assert.fail(path);
    },
  });
  script.runInContext(ctx,timeout);
  assert.deepEqual([index,errors.size,bags.size],[8,7,8],path);
}
