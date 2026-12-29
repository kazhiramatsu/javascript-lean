import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/literals/string/legacy-non-octal-escape-sequence-8-non-strict.js",{"sha256":"5a8e414bea1ea35a43db367109ef8319a7ec0ab4c96e9b2f0f20e093222f847c","profile":"stringLegacySloppy","kind":"eight","probes":1}],
  ["test/language/literals/string/legacy-non-octal-escape-sequence-9-non-strict.js",{"sha256":"28b053f3656779f1cb0ee0a06115ba861cfe4ac816522d3883309eee88981e5a","profile":"stringLegacySloppy","kind":"nine","probes":1}],
  ["test/language/literals/string/legacy-octal-escape-sequence.js",{"sha256":"b958f764dc5de806c67cbde5ba23da31c410d1caa6f03e0158363d994d9d1384","profile":"stringLegacySloppy","kind":"octal","probes":113}],
]);

const profiles = new Map([["stringLegacySloppy",{flags:["noStrict"],modes:["sloppy"]}]]);
export const { verifyEval, requireSource } = pinned(cases,profiles);

// Enumerate by test position. The separate suffix is ordinary source text
// even when it happens to be an octal digit.
function octal(probes) {
  const expect = (digits,rest = "") => {
    const value = String.fromCharCode(Number.parseInt(digits,8)) + rest;
    probes.same(value,"\\" + digits + rest);
  };
  const all = "01234567", low = "0123", high = "4567", edges = "0167";
  for (const a of all) expect(a);
  for (const a of all) expect(a,"8");
  expect("0","8");
  for (const suffix of ["","8"]) {
    for (const a of low) for (const b of edges) expect(a+b,suffix);
  }
  for (const suffix of ["","0"]) {
    for (const a of high) for (const b of edges) expect(a+b,suffix);
  }
  for (const a of low) {
    for (const yz of ["00","01","10","06","60","07","70","77"]) expect(a+yz);
  }
}

export const stringLegacySloppy = makeObserver(cases,(ctx,row,mode,spec,source) => {
  requireSource(row,spec,source);
  assert.equal(mode,"sloppy",row.path);
  const probes = literalProbes(ctx,row.path);
  return value => {
    assert.equal(value,undefined,row.path);
    switch (spec.kind) {
      case "octal": octal(probes); break;
      case "eight": probes.same("8"); break;
      case "nine": probes.same("9"); break;
      default: assert.fail(row.path);
    }
    probes.finish(spec.probes);
  };
});
