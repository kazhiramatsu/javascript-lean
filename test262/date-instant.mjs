import assert from "node:assert/strict";
import { Script } from "node:vm";

const prefix = "test/built-ins/Date/prototype/toTemporalInstant/";
const sites = new Map([
  ["length.js",["Property"]],
  ["name.js",["Property"]],
  ["prop-desc.js",["Property"]],
  ["not-a-constructor.js",["Constructor","Reflect.construct"]],
  ["this-value-non-date.js",["Brand"]],
  ["this-value-non-object.js",["Brand","Symbol","BigInt"]],
  ["this-value-invalid-date.js",[""]],
  ["this-value-valid-date.js",["","BigInt"]],
]);
export const instantDate = path => path.startsWith(prefix);

export function checkInstantDate(row,profile) {
  assert.ok(instantDate(row.path),row.path);
  const site = sites.get(row.path.slice(prefix.length));
  assert.ok(site,row.path);
  const [kind,...features] = site;
  assert.equal(profile,"temporalDateInstant"+kind,row.path);
  assert.deepEqual(row.features,["Temporal",...features],row.path);
}

// Keep the call and rethrow inside the same realm as the built-in. A
// failed trace assertion must not replace the exception seen by assert.throws.
const install = new Script(`(() => {
  const proto = Date.prototype, calls = [];
  const time = x => Reflect.apply(proto.getTime,x,[]);
  const read = receiver => {
    try { return {ms:time(receiver)}; }
    catch (error) { return {error}; }
  };
  proto.toTemporalInstant = new Proxy(proto.toTemporalInstant,{apply(fn,self,args) {
    const record = {self,args,before:read(self)};
    calls.push(record);
    try {
      record.result = Reflect.apply(fn,self,args);
      return record.result;
    } catch (err) {
      record.error = err;
      throw err;
    } finally {
      record.after = read(self);
    }
  }});
  return {proto,TypeError,RangeError,instant:Temporal.Instant.prototype,calls};
})()`);
const milliseconds = [0,123456789,-123456789,-8640000000000000,8640000000000000];

export function observeInstantDate(row,script,ctx) {
  const {path} = row, file = path.slice(prefix.length);
  const {proto,TypeError,RangeError,instant,calls} = install.runInContext(ctx,{timeout:1000});
  const valid = file === "this-value-valid-date.js", invalid = file === "this-value-invalid-date.js";
  const object = file === "this-value-non-date.js";
  script.runInContext(ctx,{timeout:1000});
  assert.equal(calls.length,valid ? milliseconds.length : invalid ? 1 : object ? 5 : 7,path);
  const seen = new Set(), fresh = new Set();
  for (const [i,{self,args,before,after,result,error}] of calls.entries()) {
    assert.equal(args.length,0,path);
    assert.ok(!seen.has(self),path);
    seen.add(self);
    if (valid || invalid) {
      assert.equal(before.ms,invalid ? NaN : milliseconds[i],path);
      assert.equal(after.ms,before.ms,path);
    } else {
      assert.equal(Object(self) === self,object,path);
      assert.equal(Object.getPrototypeOf(before.error),TypeError.prototype,path);
      assert.equal(Object.getPrototypeOf(after.error),TypeError.prototype,path);
    }
    if (valid) {
      assert.equal(error,undefined,path);
      assert.equal(Object.getPrototypeOf(result),instant,path);
      assert.equal(result.epochNanoseconds,BigInt(before.ms) * 1000000n,path);
    } else {
      assert.equal(result,undefined,path);
      assert.equal(Object.getPrototypeOf(error),(invalid ? RangeError : TypeError).prototype,path);
    }
    assert.ok(!fresh.has(result ?? error),path);
    fresh.add(result ?? error);
  }
  if (object) assert.ok(seen.has(proto),path);
}
