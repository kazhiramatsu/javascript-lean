import assert from "node:assert/strict";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";

const pattern = /^test\/built-ins\/Temporal\/(Instant|PlainDate|PlainTime|PlainDateTime|PlainYearMonth|PlainMonthDay|ZonedDateTime)\/(prototype\/)?(from|compare|equals|since|until|toPlainDateTime|toZonedDateTime|withPlainTime)\/leap-second\.js$/;

export function leapSite(path) {
  const hit = pattern.exec(path);
  if (!hit) return;
  const [,family,proto,method] = hit;
  const from = method === "from", compare = method === "compare";
  const delta = method === "since" || method === "until";
  const replace = method === "withPlainTime";
  const combine = method === "toPlainDateTime" || method === "toZonedDateTime";
  if (!!proto === (from || compare)) return;
  if (family === "PlainDate" && !compare && !combine) return;
  if (family === "PlainMonthDay" && !from && method !== "equals") return;
  if ((combine && family !== "PlainDate") ||
      (replace && !["PlainDateTime","ZonedDateTime"].includes(family))) return;
  const helper = delta || (from && family.startsWith("Plain")) ||
    method === "toPlainDateTime" || (replace && family === "PlainDateTime");
  return {family,method,compare,from,member:!!proto,
    target:replace || combine ? "PlainTime" : family,
    profile:helper ? "temporalLeapHelper" : "temporalLeap",features:["Temporal"]};
}

const clock = ["hour","microsecond","millisecond","minute","nanosecond","second"];
const date = ["day","month","monthCode","year"];

function fields(target) {
  if (target === "PlainTime") return clock;
  if (target === "PlainDateTime") return ["calendar",...[...date,...clock].sort()];
  if (target === "PlainYearMonth") return ["calendar","month","monthCode","year"];
  return ["calendar",...date];
}

// Run after the untouched Script. A single literal object can participate
// in two different conversions. Observe the actual gets on every use.
export function observeLeap({path},script,ctx) {
  const {family,method,compare,from,member,target} = leapSite(path);
  const ctor = ctx.Temporal[family], instant = target === "Instant";
  const zone = target === "ZonedDateTime", wrapped = method === "toZonedDateTime";
  const repeats = compare ? 2 : from && !zone && !instant ? 2 : 1;
  const seen = new Set();
  let count = 0, failures = 0, receiver, bag;
  wrap(member ? ctor.prototype : ctor,method,(original,self,args) => {
    const group = Math.floor(count / repeats), slot = count++ % repeats;
    assert.ok(group < (instant ? 1 : 2),path);
    if (member) {
      receiver ??= self;
      assert.equal(self,receiver,path);
      assert.equal(Object.getPrototypeOf(self),ctor.prototype,path);
    } else {
      assert.equal(self,ctor,path);
    }
    const reject = from && slot === 1 && (target !== "PlainDateTime" || group === 1);
    assert.equal(args.length,compare || reject ? 2 : 1,path);
    if (reject) {
      assert.deepEqual(Reflect.ownKeys(args[1]),["overflow"],path);
      assert.equal(args[1].overflow,"reject",path);
    }
    if (compare) assert.equal(Object.getPrototypeOf(args[1-slot]),ctor.prototype,path);
    const pos = compare ? slot : 0;
    const arg = wrapped ? args[0].plainTime : args[pos];
    if (wrapped) assert.equal(args[0].timeZone,"UTC",path);
    const reads = [];
    if (group && !zone) {
      bag ??= arg;
      assert.equal(arg,bag,path);
      assert.equal(arg.second,60,path);
      const observed = new Proxy(arg,{get(obj,k,owner) {
        reads.push(k);
        return Reflect.get(obj,k,owner);
      }});
      if (wrapped) args[0] = {...args[0],plainTime:observed};
      else args[pos] = observed;
    } else {
      assert.equal(typeof arg,"string",path);
      if (group) assert.match(arg,/\[[+-]\d\d:\d\d:60\]$/,path);
      else assert.match(arg,/T\d\d:\d\d:60/,path);
    }
    const throws = group === 1 && (zone || (reject && ["PlainTime","PlainDateTime"].includes(target)));
    let result;
    try {
      result = Reflect.apply(original,self,args);
    } catch (error) {
      assert.ok(throws,path);
      assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
      assert.equal(error.constructor,ctx.RangeError,path);
      assert.ok(!seen.has(error),path);
      seen.add(error);
      ++failures;
      throw error;
    } finally {
      assert.deepEqual(reads,group && !zone ? fields(target) : [],path);
    }
    assert.ok(!throws,path);
    if (compare) assert.equal(result,0,path);
    else if (method === "equals") assert.equal(result,true,path);
    else {
      assert.ok(!seen.has(result) && result !== receiver && result !== bag,path);
      seen.add(result);
      if (method === "since" || method === "until") assert.equal(result.blank,true,path);
      else if (target === "PlainTime" || target === "PlainDateTime") assert.equal(result.second,59,path);
    }
    return result;
  });
  script.runInContext(ctx,{timeout:1000});
  assert.equal(count,(instant ? 1 : 2) * repeats,path);
  assert.equal(failures,zone ? repeats : from && ["PlainTime","PlainDateTime"].includes(target) ? 1 : 0,path);
}
