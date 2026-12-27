// Rebuild the pinned Unicode case mappings without consulting host case APIs.
// node test262/case-ucd.mjs UnicodeData.txt SpecialCasing.txt DerivedCoreProperties.txt LICENSE.txt \
//   UnicodeData-16.txt SpecialCasing-16.txt
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { ranges, tree } from "./identifier-ucd.mjs";

export const inputs = {
  "UnicodeData.txt": "2e1efc1dcb59c575eedf5ccae60f95229f706ee6d031835247d843c11d96470c",
  "SpecialCasing.txt": "efc25faf19de21b92c1194c111c932e03d2a5eaf18194e33f1156e96de4c9588",
  "DerivedCoreProperties.txt": "24c7fed1195c482faaefd5c1e7eb821c5ee1fb6de07ecdbaa64b56a99da22c08",
  "LICENSE.txt": "e7a93b009565cfce55919a381437ac4db883e9da2126fa28b91d12732bc53d96",
};

export const previous = {
  "UnicodeData.txt": "ff58e5823bd095166564a006e47d111130813dcf8bf234ef79fa51a870edb48f",
  "SpecialCasing.txt": "8d5de354eef79f2395a54c9c7dcebbaf3d30fc962d0f85611ea97aa973a0c451",
};

function pinned(file, digest) {
  const data = readFileSync(file);
  assert.equal(createHash("sha256").update(data).digest("hex"), digest, file);
  return data.toString("utf8");
}

function code(field) {
  assert.match(field, /^[0-9A-F]{4,6}$/);
  const n = Number.parseInt(field, 16);
  assert.ok(n <= 0x10ffff);
  return n;
}

function mapping(field) {
  const result = field.split(" ").map(code);
  assert.ok(result.length && result.every(c => c < 0xd800 || c > 0xdfff));
  return result;
}

// The two single-valued fields in UnicodeData use 0-based indices 12 and 13.
// Every unconditional SpecialCasing entry replaces both simple mappings.
// Locale-sensitive entries never apply to default casing.
export function mappings(unicode, special) {
  const lower = new Map(), upper = new Map();
  let last = -1;
  for (const line of unicode.trimEnd().split("\n")) {
    const fields = line.split(";");
    assert.equal(fields.length, 15);
    const n = code(fields[0]);
    assert.ok(n > last);
    last = n;
    if (fields[12]) upper.set(n, mapping(fields[12]));
    if (fields[13]) lower.set(n, mapping(fields[13]));
  }
  const seen = new Set(), context = [];
  for (const line of special.split("\n")) {
    const body = line.split("#", 1)[0].trim();
    if (!body) continue;
    const [cp, down, , up, condition, ...extra] = body.split(";").map(s => s.trim());
    assert.ok(extra.every(s => !s));
    const n = code(cp);
    if (condition) {
      if (/^(?:tr|az|lt)(?: |$)/.test(condition)) continue;
      context.push([n, condition, mapping(down), mapping(up)]);
    } else {
      assert.ok(!seen.has(n));
      seen.add(n);
      lower.set(n, mapping(down));
      upper.set(n, mapping(up));
    }
  }
  assert.deepEqual(context, [[0x3a3, "Final_Sigma", [0x3c2], [0x3a3]]]);
  assert.deepEqual(lower.get(0x3a3), [0x3c3]);
  const sorted = map => [...map].filter(([n, xs]) => xs.length !== 1 || xs[0] !== n)
    .sort(([a], [b]) => a - b);
  return [sorted(lower), sorted(upper)];
}

// A row may skip every second code point only while no intervening
// code point has any nonidentity mapping. Check the entire inverse.
export function rows(entries) {
  const result = [];
  for (let i = 0; i < entries.length; i++) {
    const [lo, [base, ...tail]] = entries[i];
    let hi = lo;
    const stride = entries[i + 1]?.[0] - lo;
    if (!tail.length && (stride === 1 || stride === 2)) {
      for (;;) {
        const next = entries[i + 1];
        if (!next || next[0] !== hi + stride || next[1].length !== 1 ||
            next[1][0] !== base + next[0] - lo) break;
        i++;
        hi = next[0];
      }
    }
    result.push([lo, hi, base, hi !== lo && stride === 2, tail]);
  }
  const restored = [];
  for (const [lo, hi, base, alt, tail] of result) {
    for (let i = lo; i <= hi; i += alt ? 2 : 1) restored.push([i, [base + i - lo, ...tail]]);
  }
  assert.deepEqual(restored, entries);
  return result;
}

function table(rows, indent = "  ") {
  if (!rows.length) return ".empty";
  const mid = Math.floor(rows.length / 2);
  const [lo, hi, base, alt, tail] = rows[mid];
  const node = "(.node " + [lo, hi, base, alt].join(" ") + " [" + tail.join(",") + "]";
  if (rows.length === 1) return node + " .empty .empty)";
  const pad = indent + "  ";
  return node + "\n" + pad + table(rows.slice(0, mid), pad) +
    "\n" + pad + table(rows.slice(mid + 1), pad) + ")";
}

export function tables(lower, upper) {
  return "def lowercase : Table :=\n  " + table(rows(lower)) + "\n\n" +
    "def uppercase : Table :=\n  " + table(rows(upper)) + "\n";
}

function additions(old, current) {
  const entries = new Map(current);
  for (const [c, mapping] of old) {
    assert.deepEqual(entries.get(c), mapping, "old mapping removed or changed");
    entries.delete(c);
  }
  return [...entries];
}

export function generate(unicode, special, derived, license) {
  const [lower, upper] = mappings(unicode, special);
  const cased = ranges(derived, "Cased"), ignorable = ranges(derived, "Case_Ignorable");
  const citations = Object.entries(inputs).map(([file, digest]) => file + " SHA256 " + digest);
  return "import ObjectStringCaseTable\n\n/-\n" +
    "Generated by test262/case-ucd.mjs from Unicode 17.0.0.\n" +
    "https://www.unicode.org/Public/17.0.0/ucd/\n" + citations.join("\n") + "\n\n" +
    license.trimEnd() + "\n-/\n" +
    "set_option backward.match.sparseCases false\nset_option maxHeartbeats 3000000\n" +
    "namespace JsProof.Objects.Strings.Casing\n\n" +
    tables(lower, upper) + "\n" +
    "def cased : Ranges :=\n  " + tree(cased, "  ") + "\n\n" +
    "def ignorable : Ranges :=\n  " + tree(ignorable, "  ") + "\n\n" +
    "def unicode : Data := ⟨lowercase,uppercase,cased,ignorable⟩\n\n" +
    "end JsProof.Objects.Strings.Casing\n";
}

if (import.meta.main) {
  assert.equal(process.argv.length, 8);
  const data = Object.values(inputs).map((digest,i) => pinned(process.argv[i + 2], digest));
  const base = Object.values(previous).map((digest,i) => pinned(process.argv[i + 6], digest));
  const old = mappings(...base), current = mappings(...data);
  const delta = {
    source: "https://www.unicode.org/Public/16.0.0/ucd/",
    previous,
    baseline: createHash("sha256").update(tables(...old)).digest("hex"),
    lower: additions(old[0], current[0]),
    upper: additions(old[1], current[1]),
  };
  writeFileSync(new URL("case-additions.json", import.meta.url), JSON.stringify(delta, null, 2) + "\n");
  writeFileSync(new URL("../lean/ObjectStringCaseData.lean", import.meta.url), generate(...data));
}
