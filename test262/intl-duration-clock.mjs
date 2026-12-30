import assert from "node:assert/strict";
import {durationPatternGate, traceDurationCases} from "./intl-duration-pattern.mjs";

const files=new Map([
  ["test/intl402/DurationFormat/prototype/format/numeric-hour-with-zero-minutes-and-non-zero-seconds-with-auto-display-and-zero-fractional.js","4584c181fd548dfdff6dd8bb5074e9b49ee97e5e83d1a098e8c0cdb01aba63a4"],
  ["test/intl402/DurationFormat/prototype/format/numeric-hour-with-zero-minutes-and-non-zero-seconds-with-auto-display.js","d374d2b46093f11be7649edfb5aa37fcef316a1af42b3d847f04b11afad02bf9"],
  ["test/intl402/DurationFormat/prototype/format/numeric-hour-with-zero-minutes-and-non-zero-seconds.js","23c92102f2d63ff68ffecede5f96352f7f8db177c0a2111045ca19fd7dae6e1a"],
  ["test/intl402/DurationFormat/prototype/format/precision-exact-mathematical-values.js","f3e3768d7b860cbee4215ec15364206ed0b953855a60be1bdf57747df4006f80"]
]);
export const intlDurationClockSite=path=>files.has(path);
export function intlDurationClockMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDurationClock",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],["testIntl.js"],
      ["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

const units=["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];

function input(path) {
  assert.ok(files.has(path),path);
  const digital=path.endsWith("/precision-exact-mathematical-values.js");
  if(digital) {
    // Values are those of the binary64 literals. Do not use their
    // source coefficients as mathematical integers after evaluation.
    const milliseconds=Number(4503599627370497024n);
    const microseconds=Number(4503599627370494951424n);
    assert.equal(BigInt(milliseconds),4503599627370497024n,path);
    assert.equal(BigInt(microseconds),4503599627370494951424n,path);
    return {options:{style:"digital"}, entries:[
      {seconds:10000000,nanoseconds:1},
      {seconds:1,milliseconds:2,microseconds:3,nanoseconds:9007199254740991},
      {milliseconds,microseconds}
    ]};
  }
  const options={hours:"numeric"};
  if(path.includes("-auto-display"))
    Object.assign(options,{minutesDisplay:"auto",secondsDisplay:"auto"});
  if(path.includes("-zero-fractional")) options.fractionalDigits=0;
  const entries=[];
  for(const hours of [0,1])
    for(const minutes of [0,1])
      for(const seconds of [0,1]) entries.push({hours,minutes,seconds});
  for(const field of units.slice(7)) entries.push({hours:1,minutes:0,seconds:0,[field]:1});
  return {options,entries};
}

function prepare(ctx,path) {
  const {entries,options}=input(path);
  const sample=entries.find(d=>d.nanoseconds);
  const resolved=durationPatternGate(ctx,path,options,sample);
  assert.equal(resolved.style,options.style??"short",path);
  const expectedKeys=["locale","numberingSystem","style",
    ...units.flatMap(k=>[k,k+"Display"])];
  if(Object.hasOwn(options,"fractionalDigits")) expectedKeys.push("fractionalDigits");
  assert.deepEqual(Object.keys(resolved),expectedKeys,path);
  assert.equal(resolved.fractionalDigits,options.fractionalDigits,path);
  for(const [i,key] of units.entries()) {
    const style=resolved[key];
    if(i===4) assert.ok(style==="numeric"||style==="2-digit",path);
    else assert.equal(style,i<4?"short":i<7?"2-digit":"numeric",path+" "+key);
    const display=options[key+"Display"]??(i>=4&&i<=6?"always":"auto");
    assert.equal(resolved[key+"Display"],display,path+" "+key+" display");
  }
  return entries.map((duration,i)=>({
    duration,options,resolved,reuse:i!==0,json:true,message:"Duration is "+JSON.stringify(duration)
  }));
}

export function preflightIntlDurationClock(ctx,path) {
  prepare(ctx,path);
  return true;
}

export function traceIntlDurationClock(ctx,script,path) {
  const sequence=prepare(ctx,path);
  const count=traceDurationCases(ctx,script,path,sequence);
  assert.equal(count,sequence.length,path);
  return count;
}
