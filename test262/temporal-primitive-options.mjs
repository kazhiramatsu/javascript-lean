import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const route = /^test\/built-ins\/Temporal\/(PlainDateTime|PlainTime|PlainYearMonth|PlainMonthDay)\/(prototype\/)?(from|toString|add|subtract|since|until|with)\/options-invalid\.js$/;
const methods = {
  PlainDateTime:["add","subtract","since","until","with"],
  PlainMonthDay:["from","with"],
  PlainTime:["from","since","until","with","toString"],
  PlainYearMonth:["from","add","subtract","since","until"],
};

export function primitiveOptionsSite(path) {
  const hit = route.exec(path);
  if (!hit) return;
  const [,family,prototype,method] = hit;
  if (!methods[family].includes(method) || Boolean(prototype) === (method === "from")) return;
  const features = family === "PlainDateTime" ? ["Temporal","Symbol"] :
    family === "PlainMonthDay" ? ["BigInt","Symbol","Temporal"] : ["Temporal"];
  return {family,method,features,profile:"temporalPrimitiveOptions"};
}

const clock = ["hour","microsecond","millisecond","minute","nanosecond","second"];
const fields = {
  PlainMonthDay:["day","month","monthCode","year"],
  PlainYearMonth:["month","monthCode","year"],
  PlainTime:clock,
  PlainDateTime:["day","hour","microsecond","millisecond","minute","month","monthCode",
    "nanosecond","second","year"],
};

function plan(family,method,group) {
  if (method === "add" || method === "subtract")
    return ["days","hours","microseconds","milliseconds","minutes","months","nanoseconds","seconds","weeks","years"];
  if (method === "from" && group === 0) return family === "PlainTime" ? clock : ["calendar",...fields[family]];
  if (method === "with") return ["calendar","timeZone",...fields[family]];
}

export function observePrimitiveOptions({path},script,ctx) {
  const {family,method} = primitiveOptionsSite(path);
  const ctor = ctx.Temporal[family], proto = ctor.prototype;
  const mixed = family === "PlainYearMonth" && method === "from";
  const reordered = family === "PlainDateTime" ||
    (family === "PlainYearMonth" && (method === "since" || method === "until"));
  const kinds = reordered ? ["object","number","string","boolean","symbol","bigint"] :
    ["object","boolean","string","symbol","number","bigint"];
  const thrown = new Set(), values = new Map(), operands = new Map();
  let instance, count = 0;
  wrap(method === "from" ? ctor : proto,method,(fn,self,args)=>{
    instance ??= self;
    assert.equal(instance,self,path);
    if (method === "from") assert.equal(self,ctor,path);
    else assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.equal(args.length,method === "toString" ? 1 : 2,path);
    const group = Math.floor(count/6), pos = count%6, x = args.at(-1);
    assert.equal(typeof x,kinds[pos],path);
    if (typeof x === "object") assert.equal(x,null,path);
    if (group === 0) values.set(pos,x);
    else assert.equal(values.get(pos),x,path);
    const expected = plan(family,method,group), reads = [];
    if (method === "since" || method === "until" || mixed ||
        (method === "from" && family === "PlainMonthDay")) {
      if (pos === 0) operands.set(group,args[0]);
      else assert.equal(operands.get(group),args[0],path);
      if (method === "since" || method === "until" || group === 2)
        assert.equal(Object.getPrototypeOf(args[0]),proto,path);
      if (group === 1) assert.equal(typeof args[0],"string",path);
    }
    if (expected) args[0] = new Proxy(args[0],{get(obj,k,receiver) {
      reads.push(k);
      return Reflect.get(obj,k,receiver);
    }});
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      assert.equal(error.constructor,ctx.TypeError,path);
      assert.deepEqual(reads,expected ?? [],path);
      assert.ok(!thrown.has(error),path);
      thrown.add(error);
      count++;
      throw error;
    }
    assert.fail("expected TypeError in " + path);
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(count,mixed ? 18 : 6,path);
}
