import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { isFault } from "./temporal-fault.mjs";
import { observeTemporal, temporalMetadata } from "./temporal.mjs";

const profile = "temporalFault";
function row(family, method, calendar) {
  return {
    path:"test/intl402/Temporal/"+family+"/"+method+"/calendarresolvefields-error-ordering-"+calendar+".js",
    phase:"positive", type:null, flags:[], modes:["sloppy","strict"], includes:[],
    features:["Temporal","Intl.Era-monthcode"], harness:["assert.js","sta.js"],
  };
}

test("calendar error order has a closed Script grammar and no helper dependencies",()=>{
  const y = row("PlainYearMonth","from","gregory");
  temporalMetadata(y,profile);
  temporalMetadata(row("ZonedDateTime","prototype/with","japanese"),profile);
  for (const patch of [{features:["Temporal"]},{includes:["temporalHelpers.js"]},
      {modes:["strict"]},{flags:["onlyStrict"]},{harness:["assert.js"]}])
    assert.throws(()=>temporalMetadata({...y,...patch},profile));
  for (const other of [row("PlainDate","prototype/with","chinese"),
      row("PlainMonthDay","from","gregory"),row("ZonedDateTime","from","gregory"),
      row("PlainDate","compare","chinese")]) assert.equal(isFault(other.path),false);
});

test("the observer requires own undefined, an actual method call and the right constructor",
    {skip:!process.env.TEST262_TEMPORAL_NODE},()=>{
  const x = row("PlainYearMonth","from","gregory");
  const helpers = new Map([["sta.js",""],["assert.js",`
    var assert = { throws(C, run) { try { run(); } catch (_) { return; } } };
  `]]);
  const original = `
    assert.throws(TypeError, () => Temporal.PlainYearMonth.from({calendar:"gregory",month:3}));
    assert.throws(TypeError, () => Temporal.PlainYearMonth.from({calendar:"gregory",year:undefined,month:4}));
    assert.throws(RangeError, () => Temporal.PlainYearMonth.from({calendar:"gregory",year:2022,month:2,monthCode:"M07"}));
  `;
  const run = source => observeTemporal([{row:{...x,
    sha256:createHash("sha256").update(source).digest("hex")},source,profile}],helpers);
  assert.equal(run(original).observations,2);
  for (const changed of [original.replace("year:undefined,",""),
      original.replace("TypeError","RangeError"),
      original.replace("year:2022,",""),
      original.replace("() => Temporal.PlainYearMonth.from","() => void ")])
    assert.throws(()=>run(changed));
});
