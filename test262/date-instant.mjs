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

const intrinsic = new Script("({proto: Date.prototype, TypeError, RangeError, instant: Temporal.Instant.prototype})");
const milliseconds = [0,123456789,-123456789,-8640000000000000,8640000000000000];

// The original Script already ran in a separate unmodified realm.
// Observe branded entry, exact error identity and fresh Instant slots here.
export function observeInstantDate(row,script,ctx) {
  const {path} = row, file = path.slice(prefix.length);
  const {proto,TypeError,RangeError,instant} = intrinsic.runInContext(ctx,{timeout:1000});
  const valid = file === "this-value-valid-date.js", invalid = file === "this-value-invalid-date.js";
  const object = file === "this-value-non-date.js";
  const seen = new Set(), fresh = new Set();
  const time = self => Reflect.apply(proto.getTime,self,[]);
  let checks = 0;
  proto.toTemporalInstant = new Proxy(proto.toTemporalInstant,{apply(fn,self,args) {
    assert.equal(args.length,0,path);
    assert.ok(!seen.has(self),path);
    seen.add(self);
    if (valid) {
      const ms = milliseconds[checks++];
      assert.equal(time(self),ms,path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(value),instant,path);
      assert.ok(!fresh.has(value),path);
      fresh.add(value);
      assert.equal(value.epochNanoseconds,BigInt(ms) * 1000000n,path);
      assert.equal(time(self),ms,path);
      return value;
    }
    if (invalid) assert.ok(Number.isNaN(time(self)),path);
    else {
      assert.equal(Object(self) === self,object,path);
      assert.throws(() => time(self),TypeError);
    }
    try {
      const out = Reflect.apply(fn,self,args);
      assert.fail("unexpected successful call: "+typeof out);
    } catch (err) {
      assert.equal(Object.getPrototypeOf(err),(invalid ? RangeError : TypeError).prototype,path);
      assert.ok(!fresh.has(err),path);
      fresh.add(err);
      checks++;
      throw err;
    }
  }});
  script.runInContext(ctx,{timeout:1000});
  assert.equal(checks,valid ? milliseconds.length : invalid ? 1 : object ? 5 : 7,path);
  if (object) assert.ok(seen.has(proto),path);
}
