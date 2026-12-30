import assert from "node:assert/strict";
import { Script } from "node:vm";
import { traceDigitCalls } from "./temporal-fractional-digits.mjs";

const route = /^test\/built-ins\/Temporal\/(Duration|Instant|PlainTime|PlainDateTime|ZonedDateTime)\/prototype\/toString\/(fractionalseconddigits-auto|fractionalseconddigits-undefined|smallestunit-fractionalseconddigits|skip-balance)\.js$/;
export function displayTableSite(path) {
  const hit = route.exec(path);
  if (!hit) return;
  const [,family,form] = hit;
  const long = form === "skip-balance", unit = form.startsWith("smallestunit");
  if (long && family !== "Duration") return;
  const auto = form.endsWith("-auto");
  const big = auto && (family === "ZonedDateTime" || family === "Instant");
  const features = big ? ["BigInt","Temporal"] : ["Temporal"];
  const length = long ? 6 : unit ? (family === "Duration" ? 4 : 5) : family === "Duration" ? 2 : 4;
  const calls = unit ? length+1 : (auto ? 2 : 3)*length;
  const bags = calls - (long || auto ? length : 0);
  return {family,features,profile:"temporalDisplayTable",length,calls,bags,auto,unit,long,
    errors:unit ? 1 : 0,invalidUnit:unit ? "hour" : undefined,receivers:unit ? 1 : length};
}

export function observeDisplayTable(row,script,ctx) {
  const {path} = row, spec = displayTableSite(path), details = [];
  traceDigitCalls(row,script,ctx,{...spec,details});
  const tests = new Script("tests").runInContext(ctx,{timeout:1000});
  assert.equal(Object.getPrototypeOf(tests),ctx.Array.prototype,path);
  assert.equal(tests.length,spec.length,path);
  const seen = new Set();
  let k = 0;
  function call(self,type) {
    const entry = details[k++];
    assert.equal(entry.self,self,path);
    const [arg] = entry.args;
    if (type === "absent") return assert.equal(entry.args.length,0,path);
    assert.equal(entry.args.length,1,path);
    if (type === "function") return assert.equal(typeof arg,"function",path);
    assert.deepEqual(Reflect.ownKeys(arg),Reflect.ownKeys(type),path);
    for (const key of Reflect.ownKeys(type)) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(arg,key),
        {value:type[key],writable:true,enumerable:true,configurable:true},path);
    }
  }
  for (const pair of tests) {
    assert.equal(Object.getPrototypeOf(pair),ctx.Array.prototype,path);
    assert.ok(!seen.has(pair),path);
    seen.add(pair);
    assert.equal(pair.length,spec.long ? 3 : 2,path);
    const [first] = pair;
    if (spec.unit) {
      assert.equal(typeof first,"string",path);
      call(details[0].self,{smallestUnit:first,fractionalSecondDigits:5});
    } else if (spec.auto) {
      call(first,"absent");
      call(first,{fractionalSecondDigits:"auto"});
    } else if (spec.long) {
      call(first,"absent");
      call(first,{fractionalSecondDigits:9});
      call(first,{smallestUnit:"nanoseconds"});
    } else {
      call(first,{fractionalSecondDigits:undefined});
      call(first,{});
      call(first,"function");
    }
  }
  if (spec.unit) call(details[0].self,{smallestUnit:"hour",fractionalSecondDigits:5});
  assert.equal(details.length,k,path);
}
