// Execute only closed templates generated in tests/descent.mjs. The rejection
// corpus is parsed without running it, including nonterminating examples.
import { readFileSync } from "node:fs";
import { SourceTextModule, createContext } from "node:vm";
import assert from "node:assert/strict";

const { cases, negatives, runs, decisions } = JSON.parse(readFileSync(0, "utf8"));
const [unsupportedSyntax, invalid] = negatives;
for (const s of unsupportedSyntax) assert.doesNotThrow(() => new SourceTextModule(s));
for (const s of invalid) assert.throws(() => new SourceTextModule(s), SyntaxError);
assert.equal(cases.length, runs.length);
assert.equal(decisions.length, cases.length * 9);

let prefixes = 0, values = 0, index = 0, proved = 0, refuted = 0, unsupported = 0, compared = 0;
const firstFailures = [0, 0, 0];
for (const [i, c] of cases.entries()) {
  const base = BigInt(c.base), stride = BigInt(c.stride);
  const m = new SourceTextModule(c.text, { context: createContext() });
  await m.link(() => { throw Error("unexpected import"); });
  await m.evaluate();
  const rows = runs[i].split("|");
  assert.equal(rows.length, 26);
  assert.equal(rows[0], stride === 1n ? "1" : "2");
  prefixes += Number(rows[0]);
  const samples = [];
  for (let depth = 0; depth < 25; depth++) {
    const x = base + stride * BigInt(depth), actual = m.namespace.f(x);
    const steps = 18 * depth + 8;
    assert.deepEqual(rows[depth + 1].split(","), [x, actual, steps, "exhausted", actual].map(String));
    samples.push({ depth, x, actual, steps });
    values++;
  }
  for (let n = 0; n < 9; n++) {
    const [a, b, k, scale, verdict, ...witness] = decisions[index++].split(",");
    if (c.op !== "+") {
      assert.equal(verdict, "unsupported");
      assert.deepEqual(witness, []);
      unsupported++;
      continue;
    }
    let first;
    for (const { depth, x, actual, steps } of samples) {
      const lhs = BigInt(a) * x * x + BigInt(b) * x + BigInt(k);
      const rhs = BigInt(scale) * actual;
      if (lhs !== rhs && !first) first = [depth, x, actual, steps, lhs, rhs];
      compared++;
    }
    if (first) {
      assert.equal(verdict, "refuted");
      assert.deepEqual(witness, first.map(String));
      assert.ok(first[0] <= 2);
      firstFailures[first[0]]++;
      refuted++;
    } else {
      assert.equal(verdict, "proved");
      assert.deepEqual(witness, []);
      proved++;
    }
  }
}
console.log(JSON.stringify({
  source: { unsupported: unsupportedSyntax.length, invalid: invalid.length },
  execution: { modules: cases.length, values, insufficient: values, surplus: values, prefixes },
  quadratic: { proved, refuted, firstFailures, compared, unsupported },
}));
