import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/block-scope/leave/finally-block-let-declaration-only-shadows-outer-parameter-value-1.js",{"sha256":"22747f2f58927f0e0719516185e3ef0b80a77981db0e65ba6c5f65be1682914a","kind":"outerCatch","helper":false,"expected":["outer"]}],
  ["test/language/block-scope/leave/finally-block-let-declaration-only-shadows-outer-parameter-value-2.js",{"sha256":"3a7e75f54c56c79012f5ef96ca3fe209caacd79f052fc594a9970899f4ea1b76","kind":"emptyCatch","helper":false,"expected":["outer"]}],
  ["test/language/block-scope/leave/for-loop-block-let-declaration-only-shadows-outer-parameter-value-1.js",{"sha256":"1ed6b6cdfa272340e07ce68760dee92ea31a8c7774a7c2b2fe98f7ad52fb3ec9","kind":"loop","helper":false,"expected":["outer"]}],
  ["test/language/block-scope/leave/for-loop-block-let-declaration-only-shadows-outer-parameter-value-2.js",{"sha256":"528ba77af2eff2fca1dfc83453d51ca2889c88f41981d4df54d7af82e40cfa83","kind":"nestedLoop","helper":false,"expected":["outer"]}],
  ["test/language/block-scope/leave/nested-block-let-declaration-only-shadows-outer-parameter-value-1.js",{"sha256":"fc932aad3050922dc0fdcc379414e59b703acbc62ebe65c0d9805237a0db916e","kind":"break","helper":false,"expected":["outer"]}],
  ["test/language/block-scope/leave/nested-block-let-declaration-only-shadows-outer-parameter-value-2.js",{"sha256":"b7aa56ce3d3b8f1ffedaa4dd0ad3f2e0072bcab35e074f1369f5f493e8b40e87","kind":"nestedBreak","helper":false,"expected":["outer"]}],
  ["test/language/block-scope/leave/try-block-let-declaration-only-shadows-outer-parameter-value-1.js",{"sha256":"beac03f71956ef1d88843fc1adc04905d0cf0ac71a620bf17ef9b579629bc512","kind":"catch","helper":false,"expected":["outer"]}],
  ["test/language/block-scope/leave/try-block-let-declaration-only-shadows-outer-parameter-value-2.js",{"sha256":"4f93c8dbced08d67a1f72ee0952fc71dc73e01cf7012d7bfdb7dccf505f80cd1","kind":"nestedCatch","helper":false,"expected":["outer"]}],
  ["test/language/block-scope/leave/verify-context-in-finally-block.js",{"sha256":"893f9c549be39be607a104f0bc1d8cdf50841a12b332e02c0325bb517bbce291","kind":"finallyCall","helper":true,"expected":["outer"]}],
  ["test/language/block-scope/leave/verify-context-in-for-loop-block.js",{"sha256":"2cd6e2fcc12eefd6734ecb870f26e53f17a796d672483cfcf9dddb7dc35d12b4","kind":"loopCall","helper":true,"expected":["outer"]}],
  ["test/language/block-scope/leave/verify-context-in-labelled-block.js",{"sha256":"2a8160799403fc8d8a76fcddb5d6d99154c6d91af70ba6a5f6d82e448873a23d","kind":"breakCall","helper":true,"expected":["outer"]}],
  ["test/language/block-scope/leave/verify-context-in-try-block.js",{"sha256":"ea592aeeedaa33bee65367a6354ec7fd1ecff0ac5be7cb4424bde61d24c79f92","kind":"catchCall","helper":true,"expected":["outer"]}],
  ["test/language/block-scope/leave/x-after-break-to-label.js",{"sha256":"2270c0bfeb364678eee70ad1fa2337a9e7b10ac2fd99d96d7a900b98ca237044","kind":"jump","helper":false,"expected":[3,2]}],
  ["test/language/block-scope/leave/x-before-continue.js",{"sha256":"d5383e6162575ecf3e601503c01e625782c6f892b74a10db6cdf9b59b9de213b","kind":"continue","helper":false,"expected":[4,5]}],
]);


const names = ["x","e","i","j","f"];
function monitor(ctx,row,mode,spec) {
  const {path} = row;
  for (const name of names) assert.equal(name in ctx,false,path);
  const clean = noFailure(ctx,path);
  const same = sameChecks(ctx,path,spec.expected.map(v => [v,v]));
  const proto = ctx.Function.prototype;
  let direct = 0;
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,receiver,args) {
      direct++;
      return Reflect.apply(fn,receiver,args);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    same();
    clean();
    assert.equal(direct,0,path);
    const exposed = new Map();
    if (spec.helper) {
      const f = ctx.f;
      assert.equal(typeof f,"function",path);
      assert.equal(f.name,"f",path);
      assert.equal(f.length,0,path);
      assert.equal(Object.getPrototypeOf(f),proto,path);
      exposed.set("f",f);
    }
    bindings(ctx,path,names,exposed);
  };
}
export const blockLeave = makeObserver(cases,monitor);
