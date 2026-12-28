import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { captureComputed } from "./computed-async.mjs";

const cases = new Map([
  ["test/language/expressions/class/cpn-class-expr-accessors-computed-property-name-from-exponetiation-expression.js",{"sha256":"0b7e204ca163a6468d4caa05c7260c29904f5fb7fb6c8779defa0344b43dd7ea","kind":"accessors","profile":"computedPower","probes":8,"mixed":false}],
  ["test/language/expressions/class/cpn-class-expr-accessors-computed-property-name-from-math.js",{"sha256":"0a48e40809bc7a4bb3bb69973127ee9bfb1138d110bf7ccc16e7453e1360f01c","kind":"accessors","profile":"computedPower","probes":8,"mixed":true}],
  ["test/language/expressions/class/cpn-class-expr-computed-property-name-from-exponetiation-expression.js",{"sha256":"ce4273b67f9885673204b42fe9bea1290bb7ea30b74667558993a69997c5206a","kind":"methods","profile":"computedPower","probes":4,"mixed":false}],
  ["test/language/expressions/class/cpn-class-expr-computed-property-name-from-math.js",{"sha256":"612f1183ceb75a8380d7aa71f701401320b6c4632d0a3eb704c0c86918846010","kind":"methods","profile":"computedPower","probes":4,"mixed":true}],
  ["test/language/expressions/class/cpn-class-expr-fields-computed-property-name-from-exponetiation-expression.js",{"sha256":"cff4b8330553c91f93589b239562644bc8a5775118bfda1b2d0ef54b3b141e8f","kind":"fields","profile":"computedPower","probes":4,"mixed":false}],
  ["test/language/expressions/class/cpn-class-expr-fields-computed-property-name-from-math.js",{"sha256":"65423eea0397a5928a27facd17eed38093274f0e1fb91ef0daba2c7b99158663","kind":"fields","profile":"computedPower","probes":4,"mixed":true}],
  ["test/language/expressions/class/cpn-class-expr-fields-methods-computed-property-name-from-exponetiation-expression.js",{"sha256":"62a5d454e636e91e2dad03284012b1ea2235fdd25e0fc389cec6df48c65c2467","kind":"arrows","profile":"computedPower","probes":4,"mixed":false}],
  ["test/language/expressions/class/cpn-class-expr-fields-methods-computed-property-name-from-math.js",{"sha256":"964f5659b129c37daf145b24f7630ecdc7548c78c6084101ac01fd008b8864c4","kind":"arrows","profile":"computedPower","probes":4,"mixed":true}],
  ["test/language/expressions/object/cpn-obj-lit-computed-property-name-from-exponetiation-expression.js",{"sha256":"0e44a90bb10f4fb98a38107e6ce540b5bc658fb30e602e5b22becb0a6ee99aa7","kind":"object","profile":"computedPower","probes":2,"mixed":false}],
  ["test/language/expressions/object/cpn-obj-lit-computed-property-name-from-math.js",{"sha256":"ec9ee2587239d754ddd3f4ed791df5f0b4b6f0fbe07ff3ad35da978853e790d6","kind":"object","profile":"computedPower","probes":2,"mixed":true}],
  ["test/language/statements/class/cpn-class-decl-accessors-computed-property-name-from-exponetiation-expression.js",{"sha256":"5dcb4e068de60649ab4769849c354dfd55ca985276418089b07dbf4250f03bda","kind":"accessors","profile":"computedPower","probes":8,"mixed":false}],
  ["test/language/statements/class/cpn-class-decl-accessors-computed-property-name-from-math.js",{"sha256":"36fa0066b00e6a9ce47452b18d70fdb09015802a6caf7d1c5f12689ecb77b4df","kind":"accessors","profile":"computedPower","probes":8,"mixed":true}],
  ["test/language/statements/class/cpn-class-decl-computed-property-name-from-exponetiation-expression.js",{"sha256":"754a5b250fd17de6ed50ff1dec4739e5188cb65b03281ecfb59d34b7c6c37358","kind":"methods","profile":"computedPower","probes":4,"mixed":false}],
  ["test/language/statements/class/cpn-class-decl-computed-property-name-from-math.js",{"sha256":"306adf90f077273b65715b0152259427e7078179ae89139cb7e2997f2c3823c2","kind":"methods","profile":"computedPower","probes":4,"mixed":true}],
  ["test/language/statements/class/cpn-class-decl-fields-computed-property-name-from-exponetiation-expression.js",{"sha256":"72e71b16dae18aeeccd518749bde1b7ccf6e0305d5af2f7525c7e422e8b416f0","kind":"fields","profile":"computedPower","probes":4,"mixed":false}],
  ["test/language/statements/class/cpn-class-decl-fields-computed-property-name-from-math.js",{"sha256":"d652f7c420df5d089068c66031f86d84390884630b7f3f0b7038bcaa2236aa0d","kind":"fields","profile":"computedPower","probes":4,"mixed":true}],
  ["test/language/statements/class/cpn-class-decl-fields-methods-computed-property-name-from-exponetiation-expression.js",{"sha256":"d96d5db4086aead48ae94d3e85c1617b763fb5f44baf5845be2f965ed134f21a","kind":"arrows","profile":"computedPower","probes":4,"mixed":false}],
  ["test/language/statements/class/cpn-class-decl-fields-methods-computed-property-name-from-math.js",{"sha256":"c5e957de1f7a07175450e3396aac201157331f8623a1e2d4b1af61d8a12698fd","kind":"arrows","profile":"computedPower","probes":4,"mixed":true}],
]);

function install(ctx,row,mode,spec) {
  // The arithmetic result selects the descriptor only. Every value
  // observed by SameValue must agree with an independent constant literal.
  const code = spec.mixed ? "String(1+2-3*4/5**6)" : "String(2**2)";
  const key = new Script(code,{filename:"computed-power-readback.js"})
    .runInContext(ctx,{timeout:1000});
  assert.equal(typeof key,"string",row.path);
  assert.match(key,/^[-0-9IN]/,row.path);
  const expected = spec.mixed ? 2.999232 : 4;
  const bytes = new DataView(new ArrayBuffer(8));
  bytes.setFloat64(0,expected);
  assert.equal(bytes.getBigUint64(0),spec.mixed ? 0x4007fe6d58c8eef2n : 0x4010000000000000n,row.path);
  return captureComputed(ctx,row.path,spec,key,expected);
}

export const computedPower = makeObserver(cases,install);
