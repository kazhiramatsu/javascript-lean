import assert from "node:assert/strict";
import { preflightIntlRoundGroups, traceIntlRoundGroups } from "./intl-decimal-round.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/prototype/format/format-fraction-digits.js","4b62c7be5b0d59d1653eaa7c4bc65c126533712fa1bda83fff60790638654dff"],
  ["test/intl402/NumberFormat/prototype/format/format-max-min-fraction-significant-digits.js","8d3753ea6fa68788732919f04ffc46318d4d1916e72ddcd8ae5b509bf9df4a54"],
  ["test/intl402/NumberFormat/prototype/format/format-significant-digits-rounding-magnitude.js","3ef0d32dbb387dfbea93be8c2a358de00df3350ef49d2954af0f44ba24a6b43e"]
]);
export const intlRoundInputSite=path=>paths.has(path);
export const intlRoundInputProfile=path=>paths.has(path)?"intlRoundInput":undefined;

function plan(path) {
  assert.ok(paths.has(path),path);
  if(path.endsWith("/format-fraction-digits.js")) {
    let shared;
    return {
      calls:2,groups:[{size:20},{size:6,number:true}],
      options(i,bag) {
        if(i===0) shared=bag;
        assert.equal(shared,bag,path);
      },
    };
  }
  const order=["latn","arab","thai","hanidec"];
  if(path.endsWith("/format-max-min-fraction-significant-digits.js")) {
    return {order,calls:5,v3:true,
      groups:Array.from({length:5},()=>({size:1,field:"1.23456"}))};
  }
  assert.ok(path.endsWith("/format-significant-digits-rounding-magnitude.js"),path);
  return {order,calls:8,groups:[17,4,6,1,2,4,3,3].map((size,i)=>({size,number:i===2||i===4}))};
}

export function intlRoundInputMetadata(row,profile) {
  const {path}=row;
  const {v3}=plan(path);
  assert.equal(profile,intlRoundInputProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],v3?["Intl.NumberFormat-v3"]:[],
      ["testIntl.js"],["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

export function preflightIntlRoundInput(ctx,path) {
  return preflightIntlRoundGroups(ctx,path,plan(path));
}

export function traceIntlRoundInput(ctx,script,path) {
  return traceIntlRoundGroups(ctx,script,path,plan(path));
}
