import assert from "node:assert/strict";
import test from "node:test";
import { Script } from "node:vm";
import { durationRejectionSite, observeDurationRejections } from "./temporal-duration-reject.mjs";
import { temporalMetadata } from "./temporal.mjs";
import { scriptContext } from "./realm.mjs";

const profile = "temporalDurationReject";
const row = {
  path:"test/built-ins/Temporal/PlainDate/prototype/subtract/argument-mixed-sign.js",
  phase:"positive",type:null,flags:[],modes:["sloppy","strict"],features:["Temporal"],
  includes:[],harness:["assert.js","sta.js"],
};

test("only Duration.with uses the update rules for duration-like arguments", () => {
  temporalMetadata(row,profile);
  const path = row.path.replace("PlainDate/prototype/subtract","Duration/prototype/with")
    .replace("mixed-sign","not-object");
  assert.deepEqual(durationRejectionSite(path),{family:"Duration",op:"with",kind:"not-object"});
  temporalMetadata({...row,path,features:["Symbol","Temporal"]},profile);
  for (const patch of [{path},{path:path.replace("Duration","PlainDate")},
      {path:row.path.replace("subtract","with")},{path:row.path.replace("PlainDate","PlainMonthDay")},
      {modes:["strict"]},{flags:["noStrict"]},{includes:["compareArray.js"]},
      {harness:["assert.js"]},{features:["Symbol","Temporal"]}]) {
    assert.throws(() => temporalMetadata({...row,...patch},profile));
  }
});

test("matching RangeErrors do not excuse an early options read or an out-of-order field read", () => {
  const program = new Script(`
    const instance = new Temporal.PlainDate();
    for (const overflow of ["constrain","reject"]) {
      assert.throws(RangeError, () => instance.subtract({hours:1,minutes:-30},{overflow}));
    }
  `);
  function realm(extra) {
    const ctx = scriptContext();
    new Script(`
      var Temporal = { PlainDate: class PlainDate {
        subtract(bag,options) {
          ${extra}
          for (const k of ["days","hours","microseconds","milliseconds","minutes","months",
              "nanoseconds","seconds","weeks","years"]) void bag[k];
          throw new RangeError();
        }
      }};
      var assert = { throws(C,f) {
        try { f(); } catch (error) { if (error.constructor === C) return; throw error; }
        throw new Error("expected exception");
      }};
    `).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  const original = realm("");
  program.runInContext(original,{timeout:1000});
  observeDurationRejections(row,program,original,realm(""));
  for (const extra of ["void options.overflow;","void bag.years;","throw new RangeError();"]) {
    assert.throws(() => observeDurationRejections(row,program,original,realm(extra)));
  }
});
