import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { compareNumbers, numberShare, numberWords, totalWords } from "./number-strings.mjs";

function encoding(n) {
  // ECMAScript has one NaN value. Give it the same canonical word as Lean.
  if (Number.isNaN(n)) return 0x7ff8000000000000n;
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, n);
  return view.getBigUint64(0);
}

test("UTF-16 StringNumericLiteral controls agree at every binary64 bit", () => {
  const tests = readFileSync(new URL("../tests/Test262NumericTextTests.lean", import.meta.url), "utf8");
  const samples = [...tests.matchAll(/^theorem read_(\w+) : bits (\[[0-9,]*\]) = some (0x[0-9a-f]{16}) := by kernel_rfl$/gm)];
  assert.equal(samples.length, 64);
  for (const [, name, units, expected] of samples) {
    const text = String.fromCharCode(...JSON.parse(units));
    assert.equal(encoding(Number(text)), BigInt(expected), name);
  }
});

test("decimal controls partition exactly and reject incomplete, reordered or rounded output", () => {
  const words = numberWords();
  const seen = new Set();
  const reference = (_, args, input) => {
    assert.deepEqual(args, ["--run", "test262/NumberStrings.lean"]);
    const view = new DataView(new ArrayBuffer(8));
    return input.trimEnd().split("\n").map(line => {
      const word = BigInt(line);
      seen.add(word);
      view.setBigUint64(0, word);
      return String(view.getFloat64(0));
    }).join("\n") + "\n";
  };
  for (let worker = 0; worker < 12; worker++) {
    assert.equal(compareNumbers(reference, worker, 12), numberShare(worker, 12));
  }
  assert.equal(seen.size, totalWords);
  assert.deepEqual(seen, new Set(words));
  assert.throws(() => compareNumbers(() => "", 0, 1));
  assert.throws(() => compareNumbers((...a) => reference(...a).trimEnd(), 0, 1));
  assert.throws(() => compareNumbers((...a) => reference(...a).replace("5e-324", "0"), 0, 1));
  assert.throws(() => compareNumbers((...a) => reference(...a).replace("0\n5e-324", "5e-324\n0"), 0, 1));
});
