// Compare fixed JavaScript expressions and the trace of Lean's executable tick.
// Input is the JSON transcript from ValueStepCases.lean. All executable code
// and all invocation arguments are fixed here, independently of that transcript.
import assert from "node:assert/strict";
import * as fixture from "./steps.mjs";

const inputs = [
  undefined, null, false, true, 0n, 1n, -1n, 2n ** 100n,
  0, -0, NaN, Infinity, -Infinity, 1, -1, 1.5,
  "", "A", "\0", "\ud83d", "\ude00", "😀",
  "ABC", "ABCD", "ABCDE", "ABCDEF", "ABCDEFG", "ABCDEFGH", "ABCDEFGHI", "ABCDEFG😀",
];

function encode(value) {
  if (value === undefined) return "undefined";
  if (typeof value === "bigint") return String(value) + "n";
  if (typeof value === "number") {
    const word = Buffer.alloc(8);
    word.writeDoubleBE(value);
    return { bits: word.toString("hex") };
  }
  if (typeof value === "string") {
    return { utf16: Array.from({ length: value.length }, (_, i) => value.charCodeAt(i)) };
  }
  return value;
}

class Lookup {
  constructor(key) {
    this.key = key;
  }
}

function observe(run) {
  try {
    return { return: encode(run()) };
  } catch (error) {
    if (error instanceof Lookup) return { lookup: error.key };
    if (error instanceof TypeError) return { throw: "TypeError" };
    throw error;
  }
}

// A frame is pending while the deciding operand is being evaluated. Its
// pop precedes any selected branch. An exception also unwinds the frame.
function meter(stopAtLookup) {
  const events = [];
  return {
    trace: () => events.join(""),
    leaf(read) {
      events.push("L");
      return read();
    },
    frame(tag, left) {
      events.push(tag);
      try {
        return left();
      } finally {
        events.push(".");
      }
    },
    get(x, key, optional = false) {
      if (x == null) return optional ? undefined : x[key];
      if (stopAtLookup && !Object.hasOwn(x, key)) throw new Lookup(key);
      return x[key];
    },
  };
}

// Native short-circuit and conditional operators decide which reads run.
// Each intrinsic test or primitive property access is one M2 leaf.
const measured = {
  identity: (x, {leaf}) => leaf(() => x),
  fallback: (x, {leaf, frame}) => frame("~", () => leaf(() => x)) ?? leaf(() => 7n),
  truthFallback: (x, {leaf, frame}) => frame("|", () => leaf(() => x)) || leaf(() => false),
  guard: (x, {leaf, frame}) => frame("&", () => leaf(() => x)) && !frame("!", () => leaf(() => x)),
  branch: (x, {leaf, frame, get}) => frame("?", () => leaf(() => get(x, "length")))
    ? leaf(() => get(x, "0")) : !frame("!", () => leaf(() => x)),
  optionalHead: (x, {leaf, frame, get}) => frame("~", () => leaf(() => get(x, "0", true)))
    ?? leaf(() => false),
  eighth: (x, {leaf, frame, get}) => frame("?", () => leaf(() => get(x, "length") > 7))
    ? leaf(() => get(x, "7")) : leaf(() => x),
  signed: (x, {leaf, frame}) => frame("?", () => leaf(() => Object.is(x, -0)))
    ? !frame("!", () => leaf(() => x)) : leaf(() => x),
  nested: (x, {leaf, frame, get}) => frame("|", () =>
    frame("&", () => leaf(() => x)) && leaf(() => get(x, "0"))) || leaf(() => true),
  choice: (x, {leaf, frame}) => frame("?", () => leaf(() => Number.isNaN(x)))
    ? leaf(() => null) : frame("~", () => leaf(() => x)) ?? leaf(() => false),
  gated: (x, {leaf, frame, get}) => frame("&", () => leaf(() => x))
    && (frame("~", () => leaf(() => get(x, "0"))) ?? leaf(() => false)),
  optionalLength: (x, {leaf, get}) => leaf(() => get(x, "length", true)),
};

export function compareSteps(run) {
  const model = JSON.parse(run("ValueStepCases", []).join("\n"));
  assert.deepEqual(model.inputs, inputs.map(encode));
  const inventory = Object.keys(measured).sort();
  assert.deepEqual(Object.keys(fixture).sort(), inventory);
  assert.deepEqual(model.functions.map(f => f.name).sort(), inventory);

  const summary = {
    node: process.version,
    functions: inventory.length,
    inputs: inputs.length,
    comparedTraces: 0,
    directCompletions: 0,
    typeErrors: 0,
    prototypeBoundaries: 0,
    maxObservedSteps: {},
    boundaries: [],
  };

  for (const { name, supported, bound, rows } of model.functions) {
    assert.equal(supported, true, name);
    assert.equal(rows.length, inputs.length, name);
    let maximum = 0;
    for (const [i, x] of inputs.entries()) {
      const key = name + "[" + i + "]";
      const row = rows[i];
      const raw = observe(() => fixture[name](x));
      const unrestricted = meter(false);
      const instrumented = observe(() => measured[name](x, unrestricted));
      assert.deepEqual(instrumented, raw, key + " unrestricted instrumentation");

      // Stop at the precise point ordinary lookup would enter a prototype.
      // Preserve the host's independent result without asserting it as a claim.
      const guarded = meter(true);
      const expected = observe(() => measured[name](x, guarded));
      assert.deepEqual(row.output, expected, key + " machine observation");
      assert.equal(row.trace, guarded.trace(), key + " event order");
      assert.equal(row.cost, guarded.trace().length, key + " cost");
      assert.equal(row.symbolic, row.cost, key + " symbolic cost");
      assert.ok(row.cost > 0 && row.cost <= bound, key + " structural bound");
      assert.equal(row.exact, true, key + " enough fuel");
      assert.equal(row.short, true, key + " one step short");
      maximum = Math.max(maximum, row.cost);
      summary.comparedTraces++;
      if ("lookup" in expected) {
        assert.equal(Object.hasOwn(x, expected.lookup), false, key);
        summary.prototypeBoundaries++;
        summary.boundaries.push({ name, input: i, key: expected.lookup, hostCompletion: raw });
      } else {
        assert.deepEqual(row.output, raw, key + " direct completion");
        assert.equal(row.trace, unrestricted.trace(), key + " direct trace");
        summary.directCompletions++;
        if ("throw" in raw) summary.typeErrors++;
      }
    }
    summary.maxObservedSteps[name] = maximum;
  }
  assert.equal(summary.comparedTraces, inventory.length * inputs.length);
  assert.equal(summary.directCompletions + summary.prototypeBoundaries, summary.comparedTraces);
  assert.ok(summary.typeErrors > 0 && summary.prototypeBoundaries > 0);
  return summary;
}
