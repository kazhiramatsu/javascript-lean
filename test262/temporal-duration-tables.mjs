import assert from "node:assert/strict";
import { Script } from "node:vm";

const pathPattern = /^test\/built-ins\/Temporal\/(Instant|ZonedDateTime|PlainTime|PlainDate|PlainDateTime|PlainYearMonth)\/prototype\/(add|subtract)\/argument-duration-max\.js$/;
const durationKeys = ["days","hours","microseconds","milliseconds","minutes","months",
  "nanoseconds","seconds","weeks","years"];

export function durationTablesSite(path) {
  const hit = pathPattern.exec(path);
  if (!hit) return;
  const [,family,op] = hit;
  const helper = family.startsWith("Plain");
  const size = family === "Instant" ? 6 : family === "PlainYearMonth" ? 4 : 14;
  return {family,op,helper,size,features:["Temporal"],
    profile:helper ? "temporalDurationTablesHelper" : "temporalDurationTables"};
}

const arrays = [new Script("maxCases"),new Script("minCases")];
const binding = new Script("instance");
const timeout = {timeout:1000};

// Inspect only the second execution. A bag Proxy records the native
// read order. Each result must be checked before the next call begins.
export function observeDurationTables({path},script,ctx) {
  const {family,op,helper,size} = durationTablesSite(path);
  const proto = ctx.Temporal[family].prototype;
  const intrinsic = proto.toString, objects = new Set(), tables = [];
  let input, before, out, message, calls = 0, assertions = 0;
  proto[op] = new Proxy(proto[op],{
    apply(fn,self,args) {
      assert.equal(calls,assertions,path);
      assert.ok(calls < size * 2,path);
      if (!calls) {
        input = binding.runInContext(ctx,timeout);
        before = Reflect.apply(intrinsic,input,[]);
        objects.add(input);
      }
      assert.equal(self,input,path);
      const section = Number(calls >= size);
      const table = tables[section] ??= arrays[section].runInContext(ctx,timeout);
      assert.equal(table.length,size,path);
      const pair = table[calls % size];
      assert.equal(pair.length,2,path);
      const [value,label] = pair;
      assert.equal(args.length,1,path);
      assert.equal(args[0],value,path);
      message = "operation succeeds with " + label;
      const keys = [];
      if (typeof value === "object") {
        assert.ok(!objects.has(value),path);
        objects.add(value);
        args[0] = new Proxy(value,{get(target,key,receiver) {
          keys.push(key);
          return Reflect.get(target,key,receiver);
        }});
      } else assert.equal(typeof value,"string",path);
      out = Reflect.apply(fn,self,args);
      assert.deepEqual(keys,typeof value === "string" ? [] : durationKeys,path);
      assert.equal(Object.getPrototypeOf(out),proto,path);
      assert.ok(!objects.has(out),path);
      objects.add(out);
      assert.equal(Reflect.apply(intrinsic,input,[]),before,path);
      calls++;
      return out;
    },
  });
  const owner = helper ? ctx.TemporalHelpers : ctx.assert;
  const check = helper ? "assert" + family : "sameValue";
  owner[check] = new Proxy(owner[check],{
    apply(fn,self,args) {
      assert.equal(calls,assertions+1,path);
      assert.equal(args[0],helper ? out : out.epochNanoseconds,path);
      assert.equal(args.at(-1),message,path);
      const result = Reflect.apply(fn,self,args);
      assertions++;
      return result;
    },
  });
  script.runInContext(ctx,timeout);
  assert.notEqual(tables[0],tables[1],path);
  assert.equal(calls,2*size,path);
  assert.equal(assertions,calls,path);
}
