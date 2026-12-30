import assert from "node:assert/strict";
import {durationPatternGate,traceDurationCases} from "./intl-duration-pattern.mjs";

const files=new Map([
  ["test/intl402/DurationFormat/prototype/format/negative-zero.js","432869077de23fbcb05e2843d4ef5f81dcc1a4b437b8ce8a1570a462d0484215"]
]);
export const intlDurationZeroSite=path=>files.has(path);
export function intlDurationZeroMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDurationZero",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],["testIntl.js"],
      ["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

const units=["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];

// §13.5.6 can turn an otherwise short hours field into 2-digit. In
// that case later fields default to always, invalidating the empty test.
function config(ctx,path,unit,display,input) {
  const options={[unit+"Display"]:display};
  const resolved=durationPatternGate(ctx,path,options,input);
  assert.equal(resolved.style,"short",path);
  assert.deepEqual(Object.keys(resolved),["locale","numberingSystem","style",
    ...units.flatMap(k=>[k,k+"Display"])],path);
  for(const k of units) {
    assert.equal(resolved[k],"short",path+" requires TwoDigitHours=false");
    assert.equal(resolved[k+"Display"],k===unit?display:"auto",path+" "+k+"Display");
  }
  return {options,resolved};
}

function prepare(ctx,path) {
  assert.ok(files.has(path),path);
  const sequence=[];
  for(const unit of units) {
    const pos={[unit]:+0}, neg={[unit]:-0};
    const auto=config(ctx,path,unit,"auto",pos);
    const always=config(ctx,path,unit,"always",pos);
    const end=unit+' is the empty string when display is "auto"';
    sequence.push({...auto,empty:true,duration:pos,message:"+0 "+end},
      {...auto,empty:true,reuse:true,duration:neg,message:"-0 "+end},
      {...always,helper:pos,duration:neg,
        message:"-0 "+unit+" produces the same output as +0 "+unit+' when display is "always"'});
  }
  return sequence;
}

export function preflightIntlDurationZero(ctx,path) {
  prepare(ctx,path);
  return true;
}

export function traceIntlDurationZero(ctx,script,path) {
  const count=traceDurationCases(ctx,script,path,prepare(ctx,path));
  assert.equal(count,30,path);
  return count;
}
