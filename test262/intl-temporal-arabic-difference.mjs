import assert from "node:assert/strict";
import {observeTemporalLowerBound,intlTemporalLimitDifferenceMessage} from "./intl-temporal-limit-difference.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/temporal-objects-no-time-clip-non-latin-numerals.js","62a5a45883efdc6137c85a0a6d4b6289f66c8376be371dac9980fcf033357d0b"]
]);
export const intlTemporalArabicDifferenceSite=path=>files.has(path);
export function intlTemporalArabicDifferenceMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlTemporalArabicDifference",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export {intlTemporalLimitDifferenceMessage as intlTemporalArabicDifferenceMessage};

const options={year:"numeric",month:"numeric",day:"numeric",calendar:"iso8601"};
const earlier={
  text:"\u0662\u0667\u0665\u0667\u0666\u0660-\u0660\u0669-\u0661\u0663",
  assertions:[
    ["\u0661\u0663","max date should include day 13 in Arabic-Indic digits, got: "],
    ["\u0669","max date should include month 9 in Arabic-Indic digit, got: "]
  ]
};

function display(ctx,path) {
  const fmt=new ctx.Intl.DateTimeFormat("ar-EG",options);
  const ps=fmt.formatToParts(new ctx.Temporal.PlainDate(2179,4,19));
  assert.deepEqual(Array.from(ps).filter(p=>p.type!=="literal").map(p=>[p.type,p.value]),
    [["year","\u0662\u0661\u0667\u0669"],["month","\u0660\u0664"],["day","\u0661\u0669"]],path);
}

export function observeIntlTemporalArabicDifference(row,script,fresh) {
  intlTemporalArabicDifferenceMetadata(row,"intlTemporalArabicDifference");
  return observeTemporalLowerBound(row,script,fresh,
    {locale:"ar-EG",options,numberingSystem:"arab",marked:false,preflight:display,earlier});
}
