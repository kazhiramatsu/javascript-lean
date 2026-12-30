import assert from "node:assert/strict";
import test from "node:test";
import { ordinaryScript, observe, route, suggestionInputs } from "./check.mjs";
import { noDiagnostic } from "./inventory.mjs";
import { intlVariantsPath, kernelLocale, intlLocalePath, intlPluralPath, intlPluralOrderPath, intlOptionRoute } from "./intl-native.mjs";
import targets from "./targets.json" with { type:"json" };

test("Intl option reads are tied to the selected runtime and source", () => {
  for (const [path,features,sha256] of [
    [intlVariantsPath,["Intl.Locale"],"b2c1b4589959a1c94ab97ab3049489289a649ef9324e021541250063654a991f"],
    [intlLocalePath,["Intl.Locale","Intl.Locale-info"],"c2b93ea685d76e9d43a1dc4339b298323d1cf8809e1ddf66e2b9e20d07eab882"],
    [intlPluralOrderPath,["Intl.NumberFormat-v3"],"6f1c95fa4c37270f9033b0ecd55b6ebdf7b051f137143a75b4b62b31e53e5721"],
    [intlPluralPath,[],"a9c11b9c637581868c2cf4ac978c323942f15ad1ef3f8248f1bdd7273bd18644"],
  ]) {
    const profile = intlOptionRoute(path);
    const includes = path === intlPluralOrderPath ? ["compareArray.js","temporalHelpers.js"] : [];
    const row = {path,sha256,flags:[],modes:["sloppy","strict"],features,includes,
      phase:"positive",type:null,harness:["assert.js","sta.js",...includes]};
    route(row,profile);
    const inventory = { files:new Map([[path,row]]), read:()=>"/*---*/0;" };
    const wanted = [JSON.stringify([path,profile,"/*---*/","0;"])];
    assert.deepEqual(suggestionInputs(inventory,{proofOnly:true}),wanted);
    assert.deepEqual(suggestionInputs(inventory),kernelLocale(profile) ? [] : wanted);
    assert.equal(noDiagnostic.includes(path),kernelLocale(profile));
    assert.deepEqual(targets[profile],kernelLocale(profile) ? [] : [path]);
    for (const edit of [{sha256:""}, {flags:["noStrict"]}, {modes:["strict"]}, {harness:[]}, {features:["Reflect"]}])
      assert.throws(()=>route({...row,...edit},profile));
    assert.throws(()=>route(row,"intlOptions"));
    for (const kind of [profile,"positive"]) {
      const c = {row,profile:kind,source:""};
      assert.equal(ordinaryScript(c),false);
      assert.throws(()=>observe(c,new Map()),{name:"AssertionError"});
    }
  }
});
