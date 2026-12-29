import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/types/number/S8.5_A10_T1.js",{"sha256":"86e89473213fde5cd97efc27e5507f7637040f41d1486ab6b71da87552ccb8e9","profile":"numberGlobals","kind":"infinity","probes":0}],
  ["test/language/types/number/S8.5_A10_T2.js",{"sha256":"3eebe4e2fde43f1398a3818f4073f425b668f9a960429969e94bec4186d038b4","profile":"numberGlobalsSloppy","kind":"infinityWrites","probes":0}],
  ["test/language/types/number/S8.5_A4_T1.js",{"sha256":"792d0e53107f6911b482a74e16226e34dc4e823e19f0dd15196f8feb5345793c","profile":"numberGlobals","kind":"nan","probes":0}],
  ["test/language/types/number/S8.5_A4_T2.js",{"sha256":"da3f3da2e08943bd772bcd955e8a37af3cd3cfd35c2bdc9c4a12dc515045695b","profile":"numberGlobalsSloppy","kind":"nanWrites","probes":0}],
  ["test/language/types/number/S8.5_A9.js",{"sha256":"043377ca6dfd126ea2ec24dcbc2727509aa05cdf4a0fd5f2aee6fa6872f86329","profile":"numberGlobalsSloppy","kind":"numberNan","probes":0}],
]);

const profiles = new Map([
  ["numberGlobals",{flags:[],modes:["sloppy","strict"]}],
  ["numberGlobalsSloppy",{flags:["noStrict"],modes:["sloppy"]}],
]);
export const { verifyEval, requireSource } = pinned(cases,profiles);

function descriptor(base,name,value,writable,configurable,path) {
  const d = Object.getOwnPropertyDescriptor(base,name);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  assert.ok(Object.is(d.value,value),path);
  assert.equal(d.writable,writable,path);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,configurable,path);
}

function expected(kind,mode) {
  switch (kind) {
    case "nan":
    case "infinity":
      return mode === "strict" ? "use strict" : undefined;
    case "infinityWrites":
      return true;
    case "nanWrites":
      return NaN;
    case "numberNan":
      return undefined;
    default:
      throw new Error("Unknown numeric global program");
  }
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const path = row.path;
  const original = ctx.Number;
  const finish = noFailure(ctx,path);
  function unchanged() {
    descriptor(ctx,"Number",original,true,true,path);
    descriptor(ctx,"Infinity",Infinity,false,false,path);
    descriptor(ctx,"NaN",NaN,false,false,path);
    descriptor(original,"NaN",NaN,false,false,path);
  }
  unchanged();
  return output => {
    assert.ok(Object.is(output,expected(spec.kind,mode)),path);
    finish();
    unchanged();
  };
}

export const numberGlobals = makeObserver(select(cases,"numberGlobals"),monitor);
export const numberGlobalsSloppy = makeObserver(select(cases,"numberGlobalsSloppy"),monitor);
