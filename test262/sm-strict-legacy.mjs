import assert from "node:assert/strict";
import { strictGate, observeCompilations } from "./sm-strict-syntax.mjs";

const cases = new Map([
  ["test/staging/sm/strict/B.1.1.js",{"sha256":"5a7d0e478bb748fdc0faf6c47f119b947e59f18c0a511f013d8ecf81b1c5c89d","kind":"numbers","probes":4,"profile":"smStrictLegacy","dynamic":true}],
  ["test/staging/sm/strict/B.1.2.js",{"sha256":"bc062b0736bb32476834ca8e37bb88db3836c67baa54cb0137afd8c76efec0d5","kind":"strings","probes":6,"profile":"smStrictLegacy","dynamic":true}],
]);

const gate = strictGate(cases, "smStrictLegacy");
export const { permitsEval, verifyEval } = gate;

function expected(kind) {
  if (kind === "numbers") return [
    ["'use strict'; 010", true],
    ["010", false],
    ['function f() { "use strict"; 010; }', true],
    ['function f() { "use strict"; }; 010', false],
    ["function f() { 010; }", false],
  ];
  return ["010", "00", "1", "08", "0", "0x"].flatMap(digits => {
    const body = '"\\' + digits + '"';
    const legacy = digits !== "0" && digits !== "0x";
    return [["'use strict'; " + body, legacy], [body, false]];
  });
}

export const smStrictLegacy = gate.observer((ctx, {path}, spec) => {
  const verify = observeCompilations(ctx, path);
  return result => {
    assert.equal(result, undefined, path);
    verify(expected(spec.kind));
  };
});
