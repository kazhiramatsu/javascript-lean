import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { conversionReceipt, proveConversions } from "./harness-proofs.mjs";
import { basisFor, prepareBases, proofTemplates } from "./bases.mjs";

test("conversion table replay checks the digest before compilation and compares the exact echo", () => {
  const body = "a\nb\n";
  const audit = "'JsProof.Test262.ByteConversionValues.verified' depends on axioms: [propext]";
  const output = audit + "\nsource " + JSON.stringify(body) + "\n";
  const receipt = conversionReceipt(output, body);
  assert.equal(receipt.bytes, 4);
  assert.throws(() => conversionReceipt(output, body.trimEnd()), /different helper/);
  for (const change of [
    output.replace("verified", "other"), output.replace("propext", "sorryAx"),
    output.replace("source ", ""), output + "extra\n",
  ]) assert.throws(() => conversionReceipt(change, body));
  let ran = false;
  for (const harness of [new Map(), new Map([["byteConversionValues.js", body]])]) {
    assert.throws(() => proveConversions({ harness, lean() { ran = true; } }), /conversion table/);
  }
  assert.equal(ran, false);
});

test("only known template names select a proof prelude", () => {
  for (const forged of [null, "../ReplaySearch", "toString", "ArrayScript\nimport Lean", "__proto__"]) {
    assert.throws(() => basisFor(forged), /missing proof prelude/);
  }
  assert.notEqual(basisFor("ModuleOrder"), basisFor("Module"));
  assert.equal(basisFor("ModuleOrder"), basisFor("ModuleOrderEdition"));
  assert.notEqual(basisFor("ModuleDeferredAsync"), basisFor("Module"));
  assert.equal(basisFor("ModuleDeferredAsync"), basisFor("ModuleDeferredOrder"));
  assert.notEqual(basisFor("ArrayScript"), basisFor("ArraySearch"));
  assert.notEqual(basisFor("ArraySearch"), basisFor("Negative"));
  assert.notEqual(basisFor("ArraySearch"), basisFor("Descriptor"));
  assert.notEqual(basisFor("ClassSuper"), basisFor("UpdateCoerce"));
  assert.notEqual(basisFor("FieldProperties"), basisFor("ClassRegExp"));
  assert.notEqual(basisFor("FieldProperties"), basisFor("Heritage"));
  assert.notEqual(basisFor("Heritage"), basisFor("ClassNative"));
  assert.notEqual(basisFor("StringCreation"), basisFor("RegExpMatches"));
  assert.notEqual(basisFor("ForInResize"), basisFor("ForOfAbrupt"));
  assert.notEqual(basisFor("KeyedTable"), basisFor("WeakLife"));
  assert.notEqual(basisFor("StringObserver"), basisFor("BigIntWidth"));
});

test("resizable array searches use a separate proof process from the callback machines", () => {
  const name = basisFor("IteratorLocate");
  assert.notEqual(name, basisFor("IteratorResize"));
  assert.notEqual(name, basisFor("IteratorResizeCallback"));
  const code = readFileSync(new URL("./" + name + ".lean", import.meta.url), "utf8");
  assert.match(code, /^import Test262IteratorLocateStage$/m);
  assert.doesNotMatch(code, /^import (FlowIteratorResize|FlowIteratorAttempt|FlowTypedRABAttempt)/m);
});

test("length tracking replays do not load unrelated resize and callback proofs", () => {
  const name = basisFor("TypedRABLength");
  assert.notEqual(name, basisFor("IteratorResize"));
  assert.notEqual(name, basisFor("TypedRABWindow"));
  const code = readFileSync(new URL("./" + name + ".lean", import.meta.url), "utf8");
  assert.deepEqual(code.match(/^import .+$/gm), [
    "import ReplayBasis", "import Test262TypedRABLength", "import FlowResizeLengthFile",
  ]);
});

test("resizable callbacks, edits, searches, saved views and copies use separate Lean imports", () => {
  const clients = ["IteratorResize", "IteratorResizeSlice", "IteratorSearch",
    "TypedRABWindow", "TypedRABFloat", "TypedRABLength", "IteratorLocate"];
  assert.equal(new Set(clients.map(basisFor)).size, clients.length);
  for (const template of clients) {
    const name = basisFor(template);
    const code = readFileSync(new URL("./" + name + ".lean", import.meta.url), "utf8");
    if (code.includes("ReplayFragments in")) {
      assert.match(code, /^import Test262ReplayFragments$/m);
    }
    if (template !== "IteratorResize") {
      assert.doesNotMatch(code, /^import FlowIteratorResizeCallbackFile$/m);
    }
  }
});

test("each replay prelude has a single registry entry", () => {
  const code = readFileSync(new URL("./bases.mjs",import.meta.url),"utf8");
  const labels = [...code.matchAll(/^  (Replay\w+): \[/gm)].map(m => m[1]);
  assert.ok(labels.length > 0);
  const unique = new Set();
  for (const name of labels) {
    assert.ok(!unique.has(name),"duplicate replay prelude "+name);
    unique.add(name);
  }
});

test("each template's snapshot elaborator belongs to its assigned replay prelude", () => {
  const sources = new Map();
  const source = name => {
    if (!sources.has(name)) {
      sources.set(name, readFileSync(new URL("./" + name + ".lean", import.meta.url), "utf8"));
    }
    return sources.get(name);
  };
  const mismatches = [];
  for (const template of proofTemplates()) {
    const prelude = basisFor(template);
    for (const [term] of source(template).matchAll(/\b\w+Snapshot%/g)) {
      if (!source(prelude).includes('elab "' + term + '"')) {
        mismatches.push({ template, prelude, term });
      }
    }
  }
  assert.deepEqual(mismatches, []);
});

function worker(fn) {
  const dir = mkdtempSync(join(tmpdir(), "js-lean-bases-"));
  const src = path => readFileSync(new URL("../" + path, import.meta.url), "utf8");
  try {
    fn({ dir, src });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("workers prepare only the groups they need and reuse each one within the worker", () => {
  const calls = [];
  for (let i = 0; i < 2; i++) worker(({ dir, src }) => {
    const select = prepareBases({ dir, src, lean(unit, args, input, cwd) {
      assert.equal(input, "");
      assert.equal(cwd, dir);
      assert.deepEqual(args, ["-o", unit + ".olean", unit + ".lean"]);
      const code = readFileSync(join(dir, args[2]), "utf8");
      assert.equal(code, src("test262/" + (unit === "ReplayBasis" ? "Prelude" : unit) + ".lean"));
      assert.doesNotMatch(code, /include_str|Case\d+\./);
      calls.push(unit);
      return "";
    }});
    const settings = src("test262/Replay.lean");
    const a = select("ArrayScript");
    assert.equal(a, "import " + basisFor("ArrayScript") + "\n\n" + settings);
    assert.equal(select("IsArrayScript"), a);
    assert.equal(select("ArrayScript"), a);
    assert.throws(() => select("Case0.raw"));
    assert.equal(select("ArraySearch"), "import " + basisFor("ArraySearch") + "\n\n" + settings);
  });
  const once = ["ReplayBasis", basisFor("ArrayScript"), basisFor("ArraySearch")];
  assert.deepEqual(calls, [...once, ...once]);
});

test("unexpected compiler output leaves a prelude unprepared", () => {
  worker(({ dir, src }) => {
    let attempts = 0;
    const select = prepareBases({ dir, src, lean(unit) {
      if (unit === "ReplayBasis") return "";
      attempts++;
      return "warning";
    }});
    for (let i = 0; i < 2; i++) assert.throws(() => select("ArraySearch"), /unexpected output/);
    assert.equal(attempts, 2);
  });
});
