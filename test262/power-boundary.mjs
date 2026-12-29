import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { scripts } from "./function-checked.mjs";

export const powerBoundaryProfile = "powerBoundary";
const cases = new Map([
  ["test/language/types/number/S8.5_A13_T2.js",{"sha256":"8e1c21263fb1351e600227d2ce51df88af4c0f42a55d395532c7dfc89562f0b6","profile":"powerBoundary","kind":"limits","probes":0}],
  ["test/language/types/number/S8.5_A14_T1.js",{"sha256":"183ea2d67b1fa3079a5b89f8df79582a38c3636e2a3b82b4c0e40f4bf6201c5a","profile":"powerBoundary","kind":"positive","probes":0}],
  ["test/language/types/number/S8.5_A14_T2.js",{"sha256":"7bc58583b2f9ccf301d7fd07eacad83c0f9b2bf9a8e8a4a1cb221e453b553549","profile":"powerBoundary","kind":"negative","probes":0}],
]);

const plans = new Map([
  ["limits",{
    normal:[52,971,53,971,52,971],
    changed:[52,971,52,971],
    message:"#1: (1*(Math.pow(2,52))*(Math.pow(2,971))) === 8.98846567431158e+307. Actual: 8.988465674311579e+307",
  }],
  ["positive",{
    normal:[53,971],
    changed:[53,971,53,971],
    message:"#2: (1*(Math.pow(2,53))*(Math.pow(2,971))) === Infinity. Actual: 1.7976931348623157e+308",
  }],
  ["negative",{
    normal:[53,971],
    changed:[53,971,53,971],
    message:"#2: (-1*(Math.pow(2,53))*(Math.pow(2,971))) === Infinity. Actual: -1.7976931348623157e+308",
  }],
]);

export function validatePowerBoundary(row,profile) {
  const { path } = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(profile,powerBoundaryProfile,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[],[],[...scripts.keys()]],path);
}

function run(row,mode,source,harness,variant) {
  const { path } = row;
  const plan = plans.get(cases.get(path).kind);
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const name of row.harness) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",path);
    assert.equal(sha256(text),scripts.get(name),path);
    new Script(text,{filename:name}).runInContext(ctx,{timeout:1000});
  }
  const changed = variant === "adjacent";
  const expected = changed ? plan.changed : plan.normal;
  const math = ctx.Math;
  const original = math.pow;
  const errorProto = ctx.Test262Error.prototype;
  let calls = 0;
  if (variant !== "original") {
    const bits = new DataView(new ArrayBuffer(8));
    math.pow = new Proxy(original,{
      apply(fn,receiver,args) {
        assert.equal(fn,original,path);
        assert.equal(receiver,math,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],2,path);
        assert.ok(calls < expected.length,path);
        assert.equal(args[1],expected[calls++],path);
        const value = Reflect.apply(fn,receiver,args);
        const ideal = BigInt(1023 + args[1]) << 52n;
        bits.setFloat64(0,value,false);
        assert.equal(bits.getBigUint64(0,false),ideal,path);
        if (!changed || args[1] !== 971) return value;
        bits.setBigUint64(0,ideal-1n,false);
        return bits.getFloat64(0,false);
      }
    });
  }
  const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
  let result, failed = false;
  try {
    result = new Script(raw,{filename:path}).runInContext(ctx,{timeout:1000});
  } catch (error) {
    if (!changed || !error || Object.getPrototypeOf(error) !== errorProto) throw error;
    assert.equal(error.message,plan.message,path);
    failed = true;
  }
  assert.equal(failed,changed,path);
  assert.equal(result,undefined,path);
  assert.equal(calls,variant === "original" ? 0 : expected.length,path);
  if (variant === "original") assert.equal(math.pow,original,path);
}

export function observePowerBoundary(selection,harness) {
  if (!selection.length) return 0;
  assert.deepEqual(selection.map(x => x.row.path),[...cases.keys()]);
  let modes = 0;
  for (const {row,profile,source} of selection) {
    validatePowerBoundary(row,profile);
    assert.equal(sha256(source),row.sha256,row.path);
    for (const mode of row.modes) {
      run(row,mode,source,harness,"original");
      run(row,mode,source,harness,"recorded");
      run(row,mode,source,harness,"adjacent");
      modes++;
    }
  }
  return modes;
}
