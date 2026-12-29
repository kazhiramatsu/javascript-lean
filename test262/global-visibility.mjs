import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned, select } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/global/S10.2.3_A1.1_T1.js",{"sha256":"a3f1be953ad41188f96746000aa52d482d60df7985ebe35064ed52d294bdfb26","kind":"global","probes":3,"profile":"globalVisibility","dynamic":false,"group":0}],
  ["test/built-ins/global/S10.2.3_A1.1_T2.js",{"sha256":"1653e41c1f847c6a292e8fe29e9ab8b2ec3a18f66239c49dd3b21b486ab43e4c","kind":"global","probes":9,"profile":"globalVisibility","dynamic":false,"group":1}],
  ["test/built-ins/global/S10.2.3_A1.1_T3.js",{"sha256":"5a3df26be734e7e6cc67bbc6c60c071dd2354c9f4d42bb38b1a8f501c9f17bfd","kind":"global","probes":15,"profile":"globalVisibility","dynamic":false,"group":2}],
  ["test/built-ins/global/S10.2.3_A1.1_T4.js",{"sha256":"e7bbe717389b3d7d6980389fba40a58a33764db5bde1f741e3b2a6526abf28cd","kind":"global","probes":1,"profile":"globalVisibility","dynamic":false,"group":3}],
  ["test/built-ins/global/S10.2.3_A1.2_T1.js",{"sha256":"3b6e050d3348c953846f04d182139caaad70aa5c9875dd4705b6082b7e510697","kind":"function","probes":3,"profile":"globalVisibility","dynamic":false,"group":0}],
  ["test/built-ins/global/S10.2.3_A1.2_T2.js",{"sha256":"96a8532293cbb8ed51502ae55a9e9b840426c47ab6998ff17f8902ec404ba897","kind":"function","probes":9,"profile":"globalVisibility","dynamic":false,"group":1}],
  ["test/built-ins/global/S10.2.3_A1.2_T3.js",{"sha256":"63226c327f0506dba5ba7cf995b691e5b986ebcc4fb176c3f37dfe1992763630","kind":"function","probes":15,"profile":"globalVisibility","dynamic":false,"group":2}],
  ["test/built-ins/global/S10.2.3_A1.2_T4.js",{"sha256":"a4c5e370408552ab9dd0846fd9ce35c67c907dedd585ed0f295d1d9b85037fbf","kind":"function","probes":1,"profile":"globalVisibility","dynamic":false,"group":3}],
  ["test/built-ins/global/S10.2.3_A1.3_T1.js",{"sha256":"898208d8ecee5cf809cf971c91b22ca73ed1dc4bedfc1d66218e2da4f9f6d085","kind":"direct","probes":3,"profile":"globalVisibilityEval","dynamic":true,"group":0,"payload":"c9d566625d5f4bcd959e680a4157203c331011b4a6698b66e54313158bfd53ab"}],
  ["test/built-ins/global/S10.2.3_A1.3_T2.js",{"sha256":"4ff342742b7cdfde4c0506c872194144d7b7073cc3e36bfbdaa66cc4c2c7a0f1","kind":"direct","probes":9,"profile":"globalVisibilityEval","dynamic":true,"group":1,"payload":"40c23bc8cb4779de54ef83d5bbc5bf48fb5cb967b4bf54bc573031c5039b0f49"}],
  ["test/built-ins/global/S10.2.3_A1.3_T3.js",{"sha256":"2e9e38fcba549fa08313f6f9be856725664cd9c2c6d9c866fdd4b824e8f33dd9","kind":"direct","probes":15,"profile":"globalVisibilityEval","dynamic":true,"group":2,"payload":"81eaf5b810253617713e66d6c371ae862b45a238bc9942d973f76814834bd1c4"}],
  ["test/built-ins/global/S10.2.3_A1.3_T4.js",{"sha256":"c2fcc0eae1b6a568bcd6fab02a91d32bec43e17e9301e42316a4f6f66ed257c1","kind":"direct","probes":1,"profile":"globalVisibilityEval","dynamic":true,"group":3,"payload":"7086f887287f3356e9c6efa8fd428eb4f5a7545a583756230ead09f07f651036"}],
  ["test/built-ins/global/S10.2.3_A2.1_T1.js",{"sha256":"6efb4314c67ca0ff1ca16a4448f46931ef479dab6c2b51c3b5579848657a09c9","kind":"forIn","probes":3,"profile":"globalVisibility","dynamic":false,"group":0}],
  ["test/built-ins/global/S10.2.3_A2.1_T2.js",{"sha256":"8a8441cfa2a5075106539479616a8ce0c99fded82f5cb89307dc49094d18d469","kind":"forIn","probes":9,"profile":"globalVisibility","dynamic":false,"group":1}],
  ["test/built-ins/global/S10.2.3_A2.1_T3.js",{"sha256":"e426e017c73236dd33289373dbc96c45f9ad5204816062f77642eb458e68a354","kind":"forIn","probes":15,"profile":"globalVisibility","dynamic":false,"group":2}],
  ["test/built-ins/global/S10.2.3_A2.1_T4.js",{"sha256":"80cb546e60e8658d555251fd0d00b56dcd53a42abb402aaface5c7792b4ab609","kind":"forIn","probes":1,"profile":"globalVisibility","dynamic":false,"group":3}],
  ["test/built-ins/global/S10.2.3_A2.3_T1.js",{"sha256":"d7668e49e790f3b132cbc5410ce1259624cb5fee521dc555421b66d7a029ef3b","kind":"evalForIn","probes":3,"profile":"globalVisibilityEval","dynamic":true,"group":0,"payload":"b255a788c89479af956755c07f17b907e74d913077553d79afaa88ef3236307f"}],
  ["test/built-ins/global/S10.2.3_A2.3_T2.js",{"sha256":"a2d338f0a0915beaa0ecb8f318fc98643cd94b54f25a67b8e098a3cc553aba8c","kind":"evalForIn","probes":9,"profile":"globalVisibilityEval","dynamic":true,"group":1,"payload":"99a7fb5477351e858e9293b79364ec30355f90b4364c27f3707d88f5c66b8404"}],
  ["test/built-ins/global/S10.2.3_A2.3_T3.js",{"sha256":"88c6286cbb583c6596b77606c67c705c638dd6f446e3d2826fa96f62bfdc91c8","kind":"evalForIn","probes":15,"profile":"globalVisibilityEval","dynamic":true,"group":2,"payload":"40c471814773564ba509e14bb42cd88eaf72c9d6f49d66c38b4a59498acd72c0"}],
  ["test/built-ins/global/S10.2.3_A2.3_T4.js",{"sha256":"05ae2e44f0f2b77640e0d10fb0ee3d2acc5725fb399e2112f8f6be919bb73924","kind":"evalForIn","probes":1,"profile":"globalVisibilityEval","dynamic":true,"group":3,"payload":"33c2c8da9698d8481e42cfe0f4ccf86dfd2e9fa41beb1e5f8a2c0d1adb7257b6"}],
]);

const profiles = new Map([
  ["globalVisibility",{flags:[],modes:["sloppy","strict"]}],
  ["globalVisibilityEval",{flags:[],modes:["sloppy","strict"]}],
]);
export const { permitsEval, verifyEval, requireSource } = pinned(cases,profiles);

const groups = [
  ["NaN","Infinity","undefined"],
  ["eval","parseInt","parseFloat","isNaN","isFinite","decodeURI","decodeURIComponent",
    "encodeURI","encodeURIComponent"],
  ["Object","Function","String","Number","Array","Boolean","Date","RegExp","Error",
    "EvalError","RangeError","ReferenceError","SyntaxError","TypeError","URIError"],
  ["Math"],
];
const constants = new Map([["NaN",NaN],["Infinity",Infinity],["undefined",undefined]]);

function inspectGlobal(ctx,key,path) {
  const d = Object.getOwnPropertyDescriptor(ctx,key);
  assert.ok(d && Object.hasOwn(d,"value"),path);
  const fixed = constants.has(key);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,!fixed,path);
  assert.equal(d.writable,!fixed,path);
  assert.notEqual(d.value,null,path);
  if (fixed) assert.ok(Object.is(d.value,constants.get(key)),path);
  else if (key === "Math") assert.equal(typeof d.value,"object",path);
  else {
    assert.equal(typeof d.value,"function",path);
    assert.equal(d.value.name,key,path);
  }
  return d.value;
}

function keys(ctx) {
  const result = [];
  for (const key in ctx) result.push(key);
  return result;
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const path = row.path;
  const finish = noFailure(ctx,path);
  const names = groups[spec.group];
  assert.equal(names.length,spec.probes,path);
  const before = new Map([...names,"eval"].map(name => [name,inspectGlobal(ctx,name,path)]));
  for (const name of ["evalStr","test","x"]) assert.equal(name in ctx,false,path);
  const emitted = keys(ctx);
  for (const name of names) assert.ok(!emitted.includes(name),path);
  const additions = [];
  if (spec.dynamic) additions.push("evalStr");
  if (spec.kind === "function") additions.push("test");
  if (spec.kind === "forIn" || (spec.kind === "evalForIn" && mode === "sloppy")) additions.push("x");
  return output => {
    assert.equal(output,undefined,path);
    finish();
    for (const [name,value] of before) assert.ok(Object.is(inspectGlobal(ctx,name,path),value),path);
    const after = keys(ctx);
    assert.deepEqual(after,[...emitted,...additions],path);
    for (const name of ["evalStr","test","x"]) {
      const d = Object.getOwnPropertyDescriptor(ctx,name);
      if (!additions.includes(name)) {
        assert.equal(d,undefined,path);
        continue;
      }
      assert.ok(d && Object.hasOwn(d,"value"),path);
      assert.equal(d.enumerable,true,path);
      assert.equal(d.writable,true,path);
      assert.equal(d.configurable,name === "x" && spec.dynamic,path);
      if (name === "x") assert.equal(d.value,after.at(-1),path);
      if (name === "evalStr") {
        assert.equal(typeof d.value,"string",path);
        assert.equal(sha256(d.value),spec.payload,path);
      }
      if (name === "test") {
        assert.equal(typeof d.value,"function",path);
        assert.equal(d.value.name,name,path);
        assert.equal(d.value.length,0,path);
      }
    }
  };
}

export const globalVisibility = makeObserver(select(cases,"globalVisibility"),monitor);
export const globalVisibilityEval = makeObserver(select(cases,"globalVisibilityEval"),monitor);
