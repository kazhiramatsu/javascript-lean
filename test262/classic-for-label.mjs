import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/for/S12.6.3_A11.1_T1.js",{"sha256":"5a7e9afce3a27b7117e8c099488d03c5d19d9a31effd677c968a61ca6713ff67","kind":"continueSingle","probes":6}],
  ["test/language/statements/for/S12.6.3_A11.1_T2.js",{"sha256":"c0a4b04306a386bb1cc35756670b67d83f3f8e2ddd6907fb98e87ce12186b1f6","kind":"continuePair","probes":29}],
  ["test/language/statements/for/S12.6.3_A11_T1.js",{"sha256":"cc30857fe2d2d4f21d80a0c21c1ab29e7172a19cf56b0f095d884735c9e42047","kind":"continueSingle","probes":6}],
  ["test/language/statements/for/S12.6.3_A11_T2.js",{"sha256":"98fdc9ec9bdbe7dd2a4bdbe87fce6e683e75d2fba730a0742a54f188cc08adcb","kind":"continuePair","probes":29}],
  ["test/language/statements/for/S12.6.3_A12.1_T1.js",{"sha256":"ee0eb8a5754c046b7c9d1d89123e45122fca5be1f7115ccad58fc2f817d3890b","kind":"breakSingle","probes":7}],
  ["test/language/statements/for/S12.6.3_A12.1_T2.js",{"sha256":"fcdb59d4ad4c6d969b96eba42238dfda0a0e4fd2a325c448acd45dac1924d3c9","kind":"breakPair","probes":22}],
  ["test/language/statements/for/S12.6.3_A12_T1.js",{"sha256":"4559b6208212d7bc3b6f22aad7fd6791fc03e4459df63b8d418184c6bd978c1f","kind":"breakSingle","probes":7}],
  ["test/language/statements/for/S12.6.3_A12_T2.js",{"sha256":"8b1edbd3d6c2dcf2a5ef6a2d0ed93c6e4b903c07772042eb528d4d3d760621c1","kind":"breakPair","probes":22}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorClassicForLabel,
};

// Every reset is followed by precisely the writes in the corresponding
// experiment. Compare full snapshots and the two active indices.
const allBut32 = ["00","10","11","20","21","22","30","31","33"];
const until32 = allBut32.slice(0,8);
const seven = ["00","10","11","20","21","30","31"];
const five = seven.slice(0,5);

function sequence(kind) {
  switch (kind) {
    case "continueSingle": return [[["5","6","7","8","9"],10]];
    case "breakSingle": return [[["0","1","2","3","4","5"],6]];
    case "continuePair": return [[allBut32,4,4],[until32,4,2],[allBut32,4,4]];
    case "breakPair": return [[seven,4,2],[five,2,2],[seven,4,2]];
    default: throw new Error("unknown labelled control experiment");
  }
}

function snapshots(kind) {
  const writes = [];
  const pair = kind.endsWith("Pair");
  let i,j,text;
  for (const [parts,afterI,afterJ] of sequence(kind)) {
    text = "";
    writes.push([text,i,j]);
    for (const digits of parts) {
      text += digits;
      writes.push([text,Number(digits[0]),pair ? Number(digits[1]) : undefined]);
    }
    i = afterI;
    j = afterJ;
  }
  return { i,j,text,pair,writes };
}

function state(ctx,expected,path) {
  assert.equal(ctx.__str,expected.text,path);
  assert.equal(ctx.index,expected.i,path);
  assert.equal(ctx.index_n,expected.j,path);
  assert.equal(Object.hasOwn(ctx,"index_n"),expected.pair,path);
}

// Re-evaluate the original Script in a separate realm. The primary
// observation never replaces the ordinary global data binding.
function track(source,path,mode,expected) {
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  let value,seen = 0;
  new Script("class Test262Error extends Error {}").runInContext(ctx,{ timeout:1000 });
  Object.defineProperty(ctx,"__str",{
    enumerable:true,configurable:true,
    get() { return value; },
    set(text) {
      assert.ok(seen < expected.writes.length,path);
      const [written,i,j] = expected.writes[seen++];
      assert.equal(text,written,path);
      assert.equal(ctx.index,i,path);
      assert.equal(ctx.index_n,j,path);
      value = text;
    }
  });
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{ filename:path }).runInContext(ctx,{ timeout:1000 });
  assert.equal(result,undefined,path);
  assert.equal(seen,expected.writes.length,path);
  state(ctx,expected,path);
}

function monitorClassicForLabel(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  const expected = snapshots(spec.kind);
  assert.equal(expected.writes.length,spec.probes,path);
  return completion => {
    assert.equal(completion,undefined,path);
    state(ctx,expected,path);
    const stored = Object.getOwnPropertyDescriptor(ctx,"__str");
    assert.equal(stored.value,expected.text,path);
    assert.equal(stored.writable,true,path);
    track(source,path,mode,expected);
  };
}
