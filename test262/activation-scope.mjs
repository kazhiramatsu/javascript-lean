import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select } from "./function-checked.mjs";


const cases = new Map([
  ["test/language/function-code/block-decl-onlystrict.js",{"sha256":"2156a336661d633c08c6b659b71feddb46039fe000c3c07f95b374f05ebecc13","profile":"activationScopeStrict","kind":0,"probes":2}],
  ["test/language/function-code/eval-param-env-with-computed-key.js",{"sha256":"a7357944ee8882acc24b0ec341c855886e5d23104fa433b8f966ea1364265602","profile":"activationScopeSloppy","kind":1,"probes":1,"dynamic":true}],
  ["test/language/function-code/eval-param-env-with-prop-initializer.js",{"sha256":"b76cf9be04892fbaa732873056b94fd83011f9297068b039edcbc024e0fc0d61","profile":"activationScopeSloppy","kind":2,"probes":1,"dynamic":true}],
  ["test/language/function-code/switch-case-decl-onlystrict.js",{"sha256":"9e73426492aaffd60dc225e7b49dd5655f3e1a727bbe60375c719565e286a169","profile":"activationScopeStrict","kind":3,"probes":2}],
  ["test/language/function-code/switch-dflt-decl-onlystrict.js",{"sha256":"8ee247524bded3abf272f69f240fc8d77fc6d76525b8a076cb267fcdc227d50f","profile":"activationScopeStrict","kind":4,"probes":2}],
]);

const profiles = new Map([
  ["activationScopeStrict",{flags:["onlyStrict"],modes:["strict"]}],
  ["activationScopeSloppy",{flags:["noStrict"],modes:["sloppy"]}]
]);
export const {verifyEval,permitsEval,requireSource} = pinned(cases,profiles);

function ordinary(path,ctx,name,fnProto,objectProto) {
  const f = ctx[name];
  assert.equal(typeof f,"function",path);
  expectData(path,ctx,name,f,true,true,false);
  assert.equal(Object.getPrototypeOf(f),fnProto,path);
  expectData(path,f,"name",name,false,false,true);
  expectData(path,f,"length",1,false,false,true);
  expectData(path,f,"prototype",f.prototype,true,false,false);
  assert.equal(Object.getPrototypeOf(f.prototype),objectProto,path);
  expectData(path,f.prototype,"constructor",f,true,false,true);
}


function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const fn = ctx.Function.prototype, base = ctx.Object.prototype;
  const ref = ctx.ReferenceError, original = ctx.eval;
  const clean = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  const key = "evalInComputedPropertyKey", prop = "evalInPropertyInitializer";
  const names = ["err1","err2","f","exception","ignored","x",key,prop];
  for (const x of names) assert.equal(x in ctx,false,path);
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,original,path);
    assert.equal(ctx.ReferenceError,ref,path);
    let globals;
    if (spec.dynamic) {
      assert.equal(mode,"sloppy",path);
      const name = spec.kind === 1 ? key : prop;
      globals = [name,"x"];
      ordinary(path,ctx,name,fn,base);
      expectData(path,ctx,"x","outer",true,true,false);
      probes.same("inner");
    } else {
      assert.equal(mode,"strict",path);
      globals = ["err1","err2"];
      assert.notEqual(ctx.err1,ctx.err2,path);
      for (const name of globals) {
        const error = ctx[name];
        expectData(path,ctx,name,error,true,true,false);
        assert.equal(Object.getPrototypeOf(error),ref.prototype,path);
        assert.equal(Object.hasOwn(error,"constructor"),false,path);
        assert.equal(error.constructor,ref,path);
        probes.same(ref);
      }
    }
    probes.finish(spec.probes);
    for (const name of names) assert.equal(Object.hasOwn(ctx,name),globals.includes(name),path);
  };
}

export const activationScopeStrict = makeObserver(select(cases,"activationScopeStrict"),monitor);
export const activationScopeSloppy = makeObserver(select(cases,"activationScopeSloppy"),monitor);
