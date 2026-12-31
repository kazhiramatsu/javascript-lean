import assert from "node:assert/strict";
import {observeTemporalLowerBound,intlTemporalLimitDifferenceMessage} from "./intl-temporal-limit-difference.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/temporal-objects-no-time-clip-weekday.js","faf5b4b4d8ffc6bde14c13a52963b20529085857a975f4d83814c6704a52be72"],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-objects-no-time-clip-weekday.js","605ce4eaac1288ec7a798448a0755b2050e1fead674d1d24b93035d7483456dc"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-objects-no-time-clip-weekday.js","71c420e73715c90a445b03aa82c07783b5e761e2593b2cb80769671f03100a0f"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-objects-no-time-clip-weekday.js","945843be16bf5718ab921e9bb9268eee47f219b5a0513564c787e27fa8cd9c73"]
]);
export const intlTemporalWeekdayDifferenceSite=path=>files.has(path);
export function intlTemporalWeekdayDifferenceMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlTemporalWeekdayDifference",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export {intlTemporalLimitDifferenceMessage as intlTemporalWeekdayDifferenceMessage};

const options={weekday:"long",year:"numeric",month:"long",day:"numeric",calendar:"iso8601"};

// Representative years differ from the source years by multiples of
// 400. The controls never attempt an out-of-bounds instant conversion.
function weekdays(ctx,path) {
  const fmt=new ctx.Intl.DateTimeFormat("en",options);
  const low=new ctx.Temporal.PlainDate(2179,4,19);
  const high=new ctx.Temporal.PlainDate(2560,9,13);
  assert.deepEqual([low.dayOfWeek,high.dayOfWeek],[1,6],path);
  function select(rows,name) {
    return Array.from(rows).filter(p=>p.type===name).map(p=>p.value);
  }
  for(const [d,k,day] of [[low,"Monday","19"],[high,"Saturday","13"]]) {
    const ps=fmt.formatToParts(d);
    assert.deepEqual(select(ps,"weekday"),[k],path);
    assert.deepEqual(select(ps,"day"),[day],path);
  }
  const both=fmt.formatRangeToParts(low,high);
  assert.deepEqual(select(both,"weekday"),["Monday","Saturday"],path);
  assert.deepEqual(select(both,"day"),["19","13"],path);
  if(path.split("/").at(-2)==="format") {
    const shorter=new ctx.Intl.DateTimeFormat("en",{weekday:"short",year:"numeric",month:"numeric",
      day:"numeric",hour:"numeric",minute:"numeric",calendar:"iso8601"});
    const v=new ctx.Temporal.PlainDateTime(2179,4,19,0,0,0,0,0,1);
    assert.deepEqual(select(shorter.formatToParts(v),"weekday"),["Mon"],path);
  }
}

export function observeIntlTemporalWeekdayDifference(row,script,fresh) {
  intlTemporalWeekdayDifferenceMetadata(row,"intlTemporalWeekdayDifference");
  return observeTemporalLowerBound(row,script,fresh,
    {locale:"en",options,numberingSystem:"latn",marked:false,preflight:weekdays});
}
