import assert from "node:assert/strict";

export const totalWords = 10544;

// The same boundary set is split by index on every worker. Each binary64
// exponent boundary is checked at the two neighbors and the exact power.
export function numberWords() {
  const view = new DataView(new ArrayBuffer(8));
  const bits = n => {
    view.setFloat64(0, Number(n));
    return view.getBigUint64(0);
  };
  const words = new Set([0n, 1n, 2n, 3n, 4n, 5n, 7n, 0x7ff0000000000000n, 0xfff0000000000000n,
    0xfff8000020000000n, 1n << 63n, 0x7fefffffffffffffn]);
  for (const n of [1.234567890123456, 1, 1.0000000000000002, 1000000000000000128,
    123456789.34, Math.PI, 0.1 + 0.2]) words.add(bits(n));
  for (let i = -323; i <= 308; i++) {
    const power = bits("1e" + i);
    for (let t = -1n; t <= 1n; t++) words.add(power + t);
  }
  for (let i = 1; i < 2047; i++) {
    const power = BigInt(i) << 52n;
    for (let t = -1n; t <= 1n; t++) words.add(power + t);
  }
  // Deterministic samples of both signs and a range of significands.
  let state = 1n;
  for (let i = 0; i < 2500; i++) {
    state = BigInt.asUintN(64, state * 6364136223846793005n + 1442695040888963407n);
    words.add(state);
  }
  assert.equal(words.size, totalWords);
  return [...words];
}

export function numberShare(worker, workers) {
  return Math.floor((totalWords + workers - worker - 1) / workers);
}

export function compareNumbers(lean, worker, workers) {
  const words = numberWords().filter((_, i) => i % workers === worker);
  assert.equal(words.length, numberShare(worker, workers));
  if (!words.length) return 0;
  const output = lean("number-strings", ["--run", "test262/NumberStrings.lean"], words.join("\n") + "\n");
  const lines = output.split("\n");
  assert.equal(lines.pop(), "", "incomplete Number output");
  assert.equal(lines.length, words.length, "wrong number of decimal strings");
  const view = new DataView(new ArrayBuffer(8));
  for (const [i, word] of words.entries()) {
    view.setBigUint64(0, word);
    assert.equal(lines[i], String(view.getFloat64(0)), "binary64 0x" + word.toString(16).padStart(16, "0"));
  }
  return words.length;
}
