import assert from "node:assert/strict";
import test from "node:test";
import { Script } from "node:vm";
import { traceIntlBrand, traceMissingGetter } from "./intl-brand.mjs";
import { validateVariant, variantBrandPath } from "./intl-variants.mjs";
import { scriptContext } from "./realm.mjs";

function realm() {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  new Script(`
    delete Intl.Locale.prototype.variants;
    globalThis.assert = {throws(type, thunk) {
      try { thunk(); } catch (error) {
        if (error.constructor === type) return;
        throw error;
      }
      throw new Error("expected the callback to throw");
    }};
  `).runInContext(ctx);
  return ctx;
}

test("a successful assertion on the wrong error does not prove Intl branding", () => {
  const row = {path:variantBrandPath,phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
    features:["Intl.Locale"],includes:[],harness:["assert.js","sta.js"],
    sha256:"3f347bb8f318041fff4d390ed4cf2e7b04e8cc68c346305bd8da0096984636c7"};
  validateVariant(row,"intlBrand");
  assert.throws(() => validateVariant(row,"intlGetter"));
  assert.throws(() => validateVariant({...row,includes:["propertyHelper.js"]},"intlBrand"));
  const source = "for(let i=0;i<8;++i)assert.throws(TypeError, () => (void 0).get);";
  const trace = s => traceMissingGetter(realm(),new Script(s),row.path);
  trace(source);
  for (const wrong of [source.replace("8","7"),source.replace(".get",".call"),"",
    source.replace("(void 0).get","Intl.Locale.prototype.toString.call(null)")])
    assert.throws(() => trace(wrong));
  assert.throws(() => traceIntlBrand(realm(),new Script(source),row.path));
});

test("the independent trace requires the actual function and original receiver order", () => {
  const path = "test/intl402/Locale/prototype/maximize/branding.js";
  const source = `
    const f = Intl.Locale.prototype.maximize;
    for (const x of [undefined,null,true,"",Symbol(),1,{},Intl.Locale.prototype])
      assert.throws(TypeError, () => f.call(x));
  `;
  const run = text => {
    const ctx = realm(), get = () => new Script("Intl.Locale.prototype.maximize").runInContext(ctx);
    const original = get();
    try { traceIntlBrand(ctx,new Script(text),path); }
    finally { assert.equal(get(),original); }
  };
  run(source);
  for (const changed of [source.replace("maximize","minimize"),source.replace("true","false"),
    source.replace("f.call(x)","(void 0).call(x)"),source.replace("Symbol()","Symbol.for('x')")])
    assert.throws(() => run(changed));
});
