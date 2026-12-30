import assert from "node:assert/strict";
import { Script } from "node:vm";
import { wrapUnitMethod as wrap } from "./temporal-unit-order.mjs";
import { rejectStringsSite } from "./temporal-reject-strings.mjs";
import { rejectHelperSite, rejectHelperTable } from "./temporal-reject-helper.mjs";

// Each component after a slash must start with TZLeadingChar.
// An ignored time-zone annotation still has to satisfy the grammar.
const hashes = new Map([
  ["test/built-ins/Temporal/Instant/from/argument-string-invalid.js","f818454794add2da727515d9d4ea01b2716f369c558d0d7afc7d169802999eaf"],
  ["test/built-ins/Temporal/PlainDate/from/argument-string-invalid.js","b07bbc950cd54aee11f8604e79fde9f70aa40301f74bef3404fdcdb2b1b3352d"],
  ["test/built-ins/Temporal/PlainDateTime/from/argument-string-invalid.js","c3d45df1e97615d325fc051a9684d973f5244f572968b71336cd8bfcfbda361e"],
  ["test/built-ins/Temporal/PlainMonthDay/prototype/equals/argument-string-invalid.js","6ccb5e8ea72d431ecaf4cc6cc55205e56c204ab312b7792619623cf60ba23d7a"],
  ["test/built-ins/Temporal/PlainTime/from/argument-string-invalid.js","67a765d0ab201d7b7a62d2a5b21d6c9bf7b59ca8dcccd7a22e32eca0373b611d"],
  ["test/built-ins/Temporal/PlainYearMonth/compare/argument-string-invalid.js","76e53975c64a0e3e25adfc8c42d26fc9081e0a07424a9a475ec2a1953e0f67a4"],
  ["test/built-ins/Temporal/PlainYearMonth/from/argument-string-invalid.js","853980a6d15baeee60789ad94d53ff3454a1bc37332e3e745bcecf0e1a49bb23"],
  ["test/built-ins/Temporal/PlainYearMonth/prototype/equals/argument-string-invalid.js","dd4b552c0d78bbcd6fb135aa9c83afc85f2ff214ab37279665a7c3b416c30133"],
  ["test/built-ins/Temporal/PlainYearMonth/prototype/since/argument-string-invalid.js","9a19639d618a43d48ccc6a3248a8cd8923d5174e31027e82e7566e49e4ba0de1"],
  ["test/built-ins/Temporal/PlainYearMonth/prototype/until/argument-string-invalid.js","879074353189472e0b6e8f44449c45ef9c4ce24b3dc86234f4e04cc52c80d86b"],
]);
const site = path => rejectStringsSite(path) ?? rejectHelperSite(path);
export const zoneConflict = path => hashes.has(path);
export const zoneConflictFiles = profile => [...hashes.keys()].filter(path=>site(path).profile === profile);

export function validateZoneConflict(row,profile) {
  const {path} = row;
  assert.ok(zoneConflict(path),path);
  const spec = site(path);
  const helpers = spec.profile === "temporalRejectHelper" ? ["temporalHelpers.js"] : [];
  assert.deepEqual([row.sha256,profile,row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    [hashes.get(path),spec.profile,"positive",null,[],spec.features,helpers,["assert.js","sta.js",...helpers],["sloppy","strict"]],path);
}

const suffix = "Expected a RangeError to be thrown but no exception was thrown at all";
const annotation = "[Bad/IANA/00]";
const first = {
  Instant:"2025-01-01T00:00:00Z",
  PlainDate:"2025-01-01",
  PlainDateTime:"2025-01-01",
  PlainTime:"2025-01-01T00:00:00",
  PlainMonthDay:"11-18",
  PlainYearMonth:"1976-11",
};
function description(family,method,x) {
  if (method === "compare") return '"'+x+'" is invalid (first argument)';
  if (family === "PlainDateTime") return "invalid date-time string ("+x+")";
  if (family === "PlainYearMonth" && method === "from") return "";
  if (family === "PlainYearMonth" || family === "PlainMonthDay") return '"'+x+'" is not a valid '+family+" string";
  return '"'+x+'" should not be a valid ISO string for '+(family === "Instant" ? "an " : "a ")+family;
}
function mismatch(ctx) {
  const proto = new Script("Test262Error.prototype").runInContext(ctx,{timeout:1000});
  return (error,message) => Object.getPrototypeOf(error) === proto &&
    error.message === (message ? message+" " : "")+suffix;
}

function returned(ctx,family,method,value,path) {
  if (method === "compare") return assert.equal(value,0,path);
  if (method === "equals") return assert.equal(value,true,path);
  if (method === "since" || method === "until") {
    assert.equal(Object.getPrototypeOf(value),ctx.Temporal.Duration.prototype,path);
    return assert.equal(value.blank,true,path);
  }
  assert.equal(Object.getPrototypeOf(value),ctx.Temporal[family].prototype,path);
  const expected = {Instant:"2025-01-01T00:00:00Z",PlainDate:"2025-01-01",PlainDateTime:"2025-01-01T00:00:00",
    PlainTime:"00:00:00",PlainYearMonth:"1976-11"};
  assert.equal(value.toString(),expected[family],path);
}

export function observeZoneConflict(row,script,ctx,fresh) {
  const {path} = row;
  const {family,method,profile} = site(path);
  const x = first[family]+annotation;
  const original = mismatch(ctx), second = mismatch(fresh);
  assert.throws(()=>script.runInContext(ctx,{timeout:1000}),
    e=>original(e,description(family,method,x)),path);

  // The original stops at its first failed assertion. In the separate
  // observation realm, continue only after the exact same Test262Error
  // and a normal return for a numeric-leading component.
  const ctor = fresh.Temporal[family], pair = method === "compare";
  const helper = profile === "temporalRejectHelper";
  const inputs = [], failures = [], errors = new Set();
  let pending = false, accepted = false;
  wrap(fresh.assert,"throws",(fn,self,args)=>{
    assert.equal(args[0],fresh.RangeError,path);
    assert.equal(pending,false,path);
    pending = true;
    accepted = false;
    const before = inputs.length;
    try {
      const result = Reflect.apply(fn,self,args);
      assert.equal(accepted,false,path);
      return result;
    } catch (error) {
      if (!accepted || !second(error,args[2])) throw error;
      failures.push(inputs.at(-1));
    } finally {
      assert.equal(inputs.length,before+1,path);
      pending = false;
    }
  });
  wrap(method === "from" || pair ? ctor : ctor.prototype,method,(fn,self,args)=>{
    assert.ok(pending,path);
    const arg = args[pair ? inputs.length%2 : 0];
    assert.equal(typeof arg,"string",path);
    inputs.push(arg);
    if (arg.endsWith(annotation)) {
      const value = Reflect.apply(fn,self,args);
      returned(fresh,family,method,value,path);
      accepted = true;
      return value;
    }
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      assert.equal(Object.getPrototypeOf(error),fresh.RangeError.prototype,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      throw error;
    }
    assert.fail("unexpected normal conversion of "+arg+" in "+path);
  });
  script.runInContext(fresh,{timeout:1000});
  const values = helper ? rejectHelperTable(family === "PlainMonthDay")
    : Array.from(new Script("invalidStrings").runInContext(fresh,{timeout:1000}));
  const expected = pair || (helper && method === "from") ? values.flatMap(v=>[v,v]) : values;
  assert.deepEqual(inputs,expected,path);
  assert.equal(failures[0],x,path);
  assert.deepEqual(failures,expected.filter(v=>v.endsWith(annotation)),path);
}
