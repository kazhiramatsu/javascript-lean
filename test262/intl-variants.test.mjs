import assert from "node:assert/strict";
import test from "node:test";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { validateVariant, variantFailure, variantPaths } from "./intl-variants.mjs";

test("a Locale disagreement must be the precise missing descriptor read in that realm", () => {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const run = source => new Script(source).runInContext(ctx,{timeout:1000});
  run("delete Intl.Locale.prototype.variants");
  const get = () => run("Object.getOwnPropertyDescriptor(Intl.Locale.prototype,'variants').get");
  variantFailure(ctx,get,"get");
  assert.throws(() => variantFailure(ctx,get,"set"));
  assert.throws(() => variantFailure(ctx,() => (void 0).get,"get"));
  assert.throws(() => variantFailure(ctx,() => undefined,"get"));
  run("Object.defineProperty(Intl.Locale.prototype,'variants',{get(){}});");
  assert.throws(() => variantFailure(ctx,() => run("undefined.get"),"get"));
});

test("a different helper, source, mode or path cannot reuse the reserved comparison", () => {
  const row = {path:variantPaths[0],phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
    features:["Intl.Locale"],includes:["propertyHelper.js"],harness:["assert.js","sta.js","propertyHelper.js"],
    sha256:"e1e515565bbaf7efd9ec2eb62c26042ad7cad3125d382f83e885ff783c52e7f2"};
  validateVariant(row);
  for (const edit of [{path:variantPaths[1]},{sha256:""},{harness:[]},{modes:["strict"]},
    {path:"other"},{features:[]},{phase:"runtime"}])
    assert.throws(() => validateVariant({...row,...edit}));
});
