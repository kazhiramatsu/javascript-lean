import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { Script } from "node:vm";
import { declarations, inspectBindings, inspectDeclarations, validateUnicode,
  unicodeGap, unicodeReplay, observeUnicodeGap } from "./identifiers.mjs";
import extra from "./identifier-additions.json" with { type: "json" };
import { ranges, tables } from "./identifier-ucd.mjs";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";

function intervals(property) {
  const result = [];
  for (let n = 0; n <= 0x10ffff; n++) {
    if (!property.test(String.fromCodePoint(n))) continue;
    const last = result.at(-1);
    if (last?.[1] + 1 === n) last[1] = n;
    else result.push([n, n]);
  }
  return result;
}

function extend(previous, extra) {
  const ranges = [];
  for (const [lo, hi] of [...previous, ...extra].sort(([a],[b]) => a - b)) {
    const last = ranges.at(-1);
    assert.ok(lo <= hi && (!last || last[1] < lo));
    if (last?.[1] + 1 === lo) last[1] = hi;
    else ranges.push([lo, hi]);
  }
  return ranges;
}

test("Unicode 16 engine intervals and the pinned additions reproduce both Unicode 17 ID properties", () => {
  assert.equal(process.versions.unicode, "16.0");
  const src = readFileSync(new URL("../lean/Test262UnicodeData.lean", import.meta.url), "utf8");
  const actual = src.slice(src.indexOf("def idStart"), src.indexOf("\nend JsProof.Test262.Unicode"));
  const start = intervals(/\p{ID_Start}/u), part = intervals(/\p{ID_Continue}/u);
  assert.equal(sha256(tables(start, part)), extra.baseline, "engine differs from Unicode 16.0");
  assert.ok(src.includes("SHA256 " + extra.id));
  const reference = tables(extend(start, extra.start), extend(part, extra.part));
  assert.equal(sha256(actual), sha256(reference));
});

test("UCD extraction matches only the specified property and preserves gaps", () => {
  const text = "0041..0042 ; ID_Start # first\n0043 ; ID_Start\n0044 ; XID_Start\n0045 ; ID_Start";
  assert.deepEqual(ranges(text, "ID_Start"), [[65, 67], [69, 69]]);
  assert.throws(() => ranges(text + "\n0045 ; ID_Start", "ID_Start"));
  assert.throws(() => ranges(text, "ID_Continue"));
});

function row(form) {
  return { path: "test/language/identifiers/" + form + ".js", flags: [], phase: "positive",
    type: null, modes: ["sloppy", "strict"], includes: [], harness: ["assert.js", "sta.js"],
    features: form.includes("-class") ? ["class", "class-fields-private"] : [] };
}

test("declaration modes preserve the directive and install only the declared bindings", () => {
  for (const [key, body] of [
    ["start-unicode-17.0.0", "\n\nvar Α;\nvar Β;\nvar 𐐀;\n"],
    ["part-unicode-17.0.0-escaped", "\n\nvar _\\u0300\\u200C\\u200D;\n"],
    ["start-unicode-17.0.0-class-escaped", "\n\nclass _ {\n  #\\u0391;\n  #\\u{10400};\n};\n"],
  ]) for (const mode of ["sloppy", "strict"]) {
    const ctx = scriptContext();
    const check = inspectDeclarations(ctx, row(key), body, mode);
    const text = (mode === "strict" ? '"use strict";\n' : "") + body;
    check(new Script(text).runInContext(ctx, { timeout: 1000 }));
  }
});

test("declaration observations reject aliases, extra globals and wrong metadata", () => {
  const meta = row("start-unicode-17.0.0");
  assert.throws(() => declarations(meta, "\n\nvar Α;\nvar \\u0391;\n"));
  assert.throws(() => declarations(meta, "\n\nvar \\u0300;\n"));
  assert.throws(() => validateUnicode({ ...meta, flags: ["noStrict"] }));
  assert.throws(() => validateUnicode({ ...meta, modes: ["sloppy"] }));
  assert.throws(() => validateUnicode({ ...meta, features: ["class"] }));
  const ctx = scriptContext();
  const check = inspectDeclarations(ctx, meta, "\n\nvar Α;\n", "sloppy");
  new Script("var Α; var Β;").runInContext(ctx);
  assert.throws(() => check(undefined));
});

test("decoded var bindings agree with assertion arguments even across spellings", () => {
  for (const mode of ["sloppy", "strict"]) {
    for (const body of [
      "var \\u{4e00} = 3;\nassert.sameValue(一, 3);",
      "var $\\u200c = 5;\nassert.sameValue($\\u{200C}, 5);",
      "var a = 1;\nif (a !== 1) {\n  throw new Test262Error('#a');\n}",
      "var a\\u2118; // U+2118\n",
    ]) {
      const ctx = scriptContext();
      ctx.assert = { sameValue: assert.equal };
      const check = inspectBindings(ctx, row("read"), body, mode);
      const text = (mode === "strict" ? '"use strict";\n' : "") + body;
      check(new Script(text).runInContext(ctx, { timeout: 1000 }));
    }
  }
});

test("binding observer rejects duplicate, missing, shadowed and altered observations", () => {
  const meta = row("read");
  const body = "var a = 1;\nassert.sameValue(a, 1);";
  for (const text of ["var a = 1;", "var a = 2;\nassert.sameValue(a, 2);",
      body + "\nassert.sameValue(a, 1);", body + "\nvar b;"]) {
    const ctx = scriptContext();
    ctx.assert = { sameValue: assert.equal };
    const check = inspectBindings(ctx, meta, body, "strict");
    assert.throws(() => check(new Script(text).runInContext(ctx)));
  }
  assert.throws(() => inspectBindings(scriptContext(), meta, "var a;\nvar \\u0061;", "sloppy"));
  assert.throws(() => inspectBindings(scriptContext(), meta, "var Array;", "sloppy"));
  assert.throws(() => inspectBindings(scriptContext(), meta, "var \\u200c;", "sloppy"));
});

test("Unicode slices are literal, lossless and outside the Lean program", () => {
  const template = readFileSync(new URL("UnicodeDeclarations.lean", import.meta.url), "utf8");
  for (const [kind, source, n] of [
    ["start-unicode-8.0.0", "\n\n" + "var Α;\n".repeat(385), 3],
    ["part-unicode-8.0.0-class", "\n\nclass _ {\n  #_Β;\n};\n", 1],
    ["start-unicode-7.0.0-escaped", "\n\nvar \\u{10400};\n", 1],
  ]) {
    const slices = new Map();
    const result = unicodeReplay(template, "Case41", row(kind), source, (k,v) => slices.set(k,v));
    assert.equal(slices.size, n + 2);
    assert.equal(result.match(/theorem agrees/g).length, n);
    assert.equal(result.match(/Unicode\.join/g)?.length ?? 0, n - 1);
    const words = Array.from({ length: n }, (_,i) => slices.get("Case41." + i + ".slice"));
    assert.equal(slices.get("Case41.first") + words.join("") + slices.get("Case41.last"), source);
    assert.doesNotMatch(result, /Α|Β|10400|SEGMENTS|PROOF|TEXT|RUNS/);
    assert.throws(() => unicodeReplay(template, "Case41\ndef", row(kind), source, () => {}));
    assert.throws(() => unicodeReplay(template, "Case41", row(kind), source + "x", () => {}));
  }
});

test("Unicode version disagreements need the pinned shape, a new code point and both parse errors", () => {
  assert.equal(unicodeGap.length, 8);
  const info = row("start-unicode-17.0.0");
  const sample = "var " + String.fromCodePoint(extra.start[0][0]) + ";\n";
  assert.equal(observeUnicodeGap(info, sample), 2);
  assert.throws(() => observeUnicodeGap(row("start-unicode-16.0.0"), sample));
  assert.throws(() => observeUnicodeGap(info, "var Α;\nvar !;\n"));
  assert.throws(() => observeUnicodeGap(info, "/*\n" + sample + "*/"));
  assert.throws(() => observeUnicodeGap({ ...info, modes: ["sloppy"] }, sample));
});
