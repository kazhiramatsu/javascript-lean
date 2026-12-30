import assert from "node:assert/strict";
import {Script} from "node:vm";
import {pinned} from "./function-checked.mjs";
import {durationRow,observeDurationBounds} from "./intl-duration-bounds.mjs";

const path="test/intl402/DurationFormat/prototype/format/duration-out-of-range-1.js";
const spec={profile:"intlDurationPower",sha256:"c0eeae24e4e8ea80a15281a2fbee0a4e5978590b0f4148d8233d7bde045aeea4"};
const {verifyEval,requireSource,trace}=pinned(new Map([[path,spec]]),
  new Map([[spec.profile,{modes:["sloppy","strict"],flags:[],scriptTimeoutMs:3000}]]));

export function validateIntlDurationPower(row,profile) {
  assert.equal(row.path,path);
  assert.equal(profile,spec.profile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const names=["years","months","weeks"];
const rejected=[4294967296,4294967297,9007199254740991,Number.MAX_VALUE];
const accepted=[4294967295];
function rows() {
  return names.flatMap(k=>[...rejected,...accepted].flatMap((n,i)=>
    [durationRow(k,n,i===4),durationRow(k,-n,i===4)]));
}

function monitor(ctx,observe) {
  const check=observe?observeDurationBounds(ctx,path,rows()):undefined;
  return result=>{
    assert.equal(result,undefined,path);
    const [df,units,invalid,valid]=new Script("[df,units,invalidValues,validValues]")
      .runInContext(ctx,{timeout:1000});
    for(const [array,want] of [[units,names],[invalid,rejected],[valid,accepted]]) {
      assert.equal(Object.getPrototypeOf(array),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(array),want,path);
      assert.deepEqual(Reflect.ownKeys(array),[...want.keys()].map(String).concat("length"),path);
    }
    // These are the original ** expression and both adjusted results.
    assert.equal(invalid[0],4294967296,path);
    assert.equal(invalid[1],invalid[0]+1,path);
    assert.equal(valid[0],invalid[0]-1,path);
    if(check) assert.equal(check(df),30,path);
  };
}

export function observeIntlDurationPower({row,source,profile},harness) {
  validateIntlDurationPower(row,profile);
  assert.equal(verifyEval(row,profile,harness),false,path);
  requireSource(row,spec,source);
  for(const mode of row.modes) {
    trace(row,mode,spec,source,ctx=>monitor(ctx,false));
    trace(row,mode,spec,source,ctx=>monitor(ctx,true));
  }
  return row.modes.length;
}
