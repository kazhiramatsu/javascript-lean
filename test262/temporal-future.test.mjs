import assert from "node:assert/strict";
import test from "node:test";
import { Script } from "node:vm";
import { futureSite, observeFuture } from "./temporal-future.mjs";
import { temporalMetadata } from "./temporal.mjs";
import { scriptContext } from "./realm.mjs";

const profile = "temporalFuture";
const row = {
  path:"test/intl402/Temporal/PlainDate/from/future-calendar.js",
  phase:"positive", type:null, flags:[], modes:["sloppy","strict"],
  includes:["temporalHelpers.js"], features:["Intl.Era-monthcode","Temporal"],
  harness:["assert.js","sta.js","temporalHelpers.js"],
};

test("future calendar sites require the helper and a real conversion operation", () => {
  temporalMetadata(row,profile);
  const path = row.path.replace("PlainDate/from","PlainMonthDay");
  assert.deepEqual(futureSite(path),{family:"PlainMonthDay",op:"constructor"});
  temporalMetadata({...row,path},profile);
  for (const patch of [{flags:["module"]},{modes:["strict"]},{features:["Temporal"]},
      {includes:[]},{harness:[]},{path:row.path.replace("PlainDate/from","PlainMonthDay/compare")},
      {path:row.path.replace("PlainDate/from","PlainYearMonth/prototype/withCalendar")},
      {path:row.path.replace("/from/","/prototype/from/")}]) {
    assert.throws(() => temporalMetadata({...row,...patch},profile));
  }
});

test("repeated exceptions cannot replace a missing calendar or a missing operand", () => {
  const script = new Script(`
    for (const c of TemporalHelpers.NotYetSupportedCalendars) {
      assert.throws(RangeError, () => Temporal.PlainDate.from("1970-01-01[u-ca="+c+"]"));
      assert.throws(RangeError, () => Temporal.PlainDate.from({year:1970,month:1,day:1,calendar:c}));
    }`);
  function realm() {
    const ctx = scriptContext();
    new Script(`
      const TemporalHelpers={NotYetSupportedCalendars:[
        "bangla","gujarati","kannada","marathi","odia","tamil","telugu","vikram"
      ]};
      var Temporal = { PlainDate: class PlainDate { static from() { throw new RangeError(); } } };
      var assert = { throws(C,f) {
        try { f(); } catch (error) { if (error.constructor === C) return; throw error; }
        throw new Error("missing exception");
      }};
    `).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  observeFuture(row,script,realm(),realm());
  const changed = realm();
  new Script("TemporalHelpers.NotYetSupportedCalendars.reverse()").runInContext(changed,{timeout:1000});
  assert.throws(() => observeFuture(row,script,realm(),changed));
  const fake = new Script("assert.throws(RangeError,()=>{throw new RangeError()});");
  assert.throws(() => observeFuture(row,fake,realm(),realm()));
});
