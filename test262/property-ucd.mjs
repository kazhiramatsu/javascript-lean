// Data generation only. No Test262 input and no host RegExp property lookup.
// node test262/property-ucd.mjs UCD-17.zip UCD-16.zip LICENSE.txt
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";
import { tree } from "./identifier-ucd.mjs";

const pins = {
  "17.0.0": "2066d1909b2ea93916ce092da1c0ee4808ea3ef8407c94b4f14f5b7eb263d28e",
  "16.0.0": "c86dd81f2b14a43b0cc064aa5f89aa7241386801e35c59c7984e579832634eb2",
};
const digest = value => createHash("sha256").update(value).digest("hex");
const all = [[0,0x10ffff]];

// ECMA-262 (2025), table 70. PropertyAliases.txt also includes properties
// and spellings that ECMAScript does not admit.
const binary = new Set((
  "ASCII ASCII_Hex_Digit Alphabetic Any Assigned Bidi_Control Bidi_Mirrored Case_Ignorable Cased " +
  "Changes_When_Casefolded Changes_When_Casemapped Changes_When_Lowercased Changes_When_NFKC_Casefolded " +
  "Changes_When_Titlecased Changes_When_Uppercased Dash Default_Ignorable_Code_Point Deprecated Diacritic " +
  "Emoji Emoji_Component Emoji_Modifier Emoji_Modifier_Base Emoji_Presentation Extended_Pictographic " +
  "Extender Grapheme_Base Grapheme_Extend Hex_Digit IDS_Binary_Operator IDS_Trinary_Operator ID_Continue " +
  "ID_Start Ideographic Join_Control Logical_Order_Exception Lowercase Math Noncharacter_Code_Point " +
  "Pattern_Syntax Pattern_White_Space Quotation_Mark Radical Regional_Indicator Sentence_Terminal Soft_Dotted " +
  "Terminal_Punctuation Unified_Ideograph Uppercase Variation_Selector White_Space XID_Continue XID_Start"
).split(" "));

function rows(text) {
  return text.split("\n").map(line => line.split("#",1)[0].split(";").map(s => s.trim()))
    .filter(fields => fields[0]);
}

function span(word) {
  assert.match(word, /^[0-9A-F]{4,6}(?:\.\.[0-9A-F]{4,6})?$/);
  const [lo,hi = lo] = word.split("..").map(s => Number.parseInt(s,16));
  assert.ok(lo <= hi && hi <= 0x10ffff);
  return [lo,hi];
}

export function union(raw) {
  const out = [];
  for (const [lo,hi] of raw.toSorted(([a],[b]) => a-b)) {
    const last = out.at(-1);
    if (last && lo <= last[1]+1) last[1] = Math.max(hi,last[1]);
    else out.push([lo,hi]);
  }
  return out;
}

// Both inputs are normalized lists of inclusive intervals.
export function subtract(a,b) {
  const out = [];
  let j = 0;
  for (const [lo,hi] of a) {
    let next = lo;
    while (j < b.length && b[j][1] < lo) j++;
    for (let k = j; k < b.length && b[k][0] <= hi; k++) {
      const [first,last] = b[k];
      if (first > next) out.push([next,first-1]);
      next = last+1;
    }
    if (next <= hi) out.push([next,hi]);
  }
  return out;
}

function buckets(data, split = false) {
  const map = new Map();
  for (const [raw,prop] of data) {
    for (const k of split ? prop.split(/\s+/) : [prop]) {
      if (!map.has(k)) map.set(k,[]);
      map.get(k).push(span(raw));
    }
  }
  return new Map(Array.from(map, ([k,r]) => [k,union(r)]));
}

export function scripts(items, extensions, aliases) {
  const byScript = buckets(items);
  const mask = union(extensions.map(([raw]) => span(raw)));
  const extra = buckets(extensions,true);
  const unknown = subtract(all, union([...byScript.values()].flat()));
  byScript.set("Unknown",unknown);
  const entries = [];
  for (const [short,long,...rest] of aliases) {
    if (short === "Hrkt") continue; // no code points carry this script
    // The long and short fields induce separate assertions even when
    // both spellings coincide (for instance Script=Ahom).
    const values = [long,short,...rest];
    const primary = byScript.get(long);
    assert.ok(primary?.length, long);
    const extended = union([...subtract(primary,mask), ...extra.get(short) ?? []]);
    for (const [name,key,intervals] of [["Script","sc",primary],["Script_Extensions","scx",extended]]) {
      const names = [name,key].flatMap(k => values.map(v => k + "=" + v));
      entries.push({ names, intervals });
    }
    extra.delete(short);
    byScript.delete(long);
  }
  assert.equal(extra.size + byScript.size,0);
  return entries;
}

function categories(gc, aliases) {
  return aliases.map(([short,long,...rest]) => {
    const values = [...new Set([long,short,...rest])];
    const names = ["General_Category=","gc=",""].flatMap(k => values.map(v => k + v));
    const members = short === "LC" ? ["Lu","Ll","Lt"] : [...gc.keys()].filter(k => k.startsWith(short));
    const intervals = union(members.flatMap(name => gc.get(name)));
    assert.ok(intervals.length, long);
    return { names, intervals };
  });
}

function load(file, version) {
  assert.equal(digest(readFileSync(file)),pins[version],file);
  function read(name) {
    const text = execFileSync("unzip",["-p",resolve(file),name], { encoding: "utf8", maxBuffer: 4000000 });
    return rows(text);
  }
  const values = read("PropertyValueAliases.txt");
  const aliases = key => values.filter(a => a[0] === key).map(a => a.slice(1));
  const gc = buckets(read("extracted/DerivedGeneralCategory.txt"));
  assert.deepEqual(union([...gc.values()].flat()), all);
  const data = new Map([["ASCII",[[0,127]]], ["Any",all], ["Assigned",subtract(all,gc.get("Cn"))]]);
  for (const name of ["DerivedCoreProperties.txt","DerivedNormalizationProps.txt","PropList.txt",
    "extracted/DerivedBinaryProperties.txt","emoji/emoji-data.txt"]) {
    for (const [k,intervals] of buckets(read(name).filter(r => binary.has(r[1])))) {
      assert.ok(!data.has(k),k);
      data.set(k,intervals);
    }
  }
  const alternatives = new Map(read("PropertyAliases.txt").map(([s,k,...others]) => [k,[s,...others]]));
  const entries = [...binary].map(k => {
    const names = [...new Set([k,...alternatives.get(k) ?? []])].filter(s => s !== "WSpace");
    assert.ok(data.get(k)?.length,k);
    return { names, intervals: data.get(k) };
  });
  entries.push(...categories(gc,aliases("gc")), ...scripts(read("Scripts.txt"),read("ScriptExtensions.txt"),aliases("sc")));
  const seen = new Set();
  for (const { names } of entries) for (const name of new Set(names)) {
    assert.match(name, /^[a-zA-Z_]+(?:=[a-zA-Z_]+)?$/);
    assert.ok(!seen.has(name),name);
    seen.add(name);
  }
  return entries.sort((a,b) => a.names[0] < b.names[0] ? -1 : 1);
}

const ns = "JsProof.RegExp.Property.UCD";

function branch(lo, hi, pad) {
  if (lo + 1 === hi) return "(.leaf item" + lo + ")";
  const k = Math.floor((lo + hi) / 2), next = pad + "  ";
  return "(.branch " + k + "\n" + next + branch(lo,k,next) + "\n" + next + branch(k,hi,next) + ")";
}

export function entriesSource(entries, license) {
  const out = new Map();
  let n = 0, start = 0;
  const preamble = "/-\nGenerated by test262/property-ucd.mjs from Unicode 17.0.0.\n" +
    "https://www.unicode.org/Public/17.0.0/ucd/UCD.zip\nSHA256 " + pins["17.0.0"] +
    "\n\n" + license.trimEnd() + "\n-/\nset_option maxHeartbeats 6000000\n" +
    "namespace " + ns + "\n\n";
  for (let i = 0; i < entries.length; i++) {
    n += entries[i].intervals.length;
    if (n < 1800 && i + 1 < entries.length) continue;
    const body = entries.slice(start,i+1).map(({ names, intervals }, j) =>
      "def item" + (start+j) + " : Entry :=\n  ⟨" + JSON.stringify(names) + ",\n    " +
      tree(intervals,"    ") + "⟩\n").join("\n");
    out.set("RegExpPropertyData" + out.size,
      "import RegExpPropertyIndex\n\n" + preamble + body + "\nend " + ns + "\n");
    start = i+1;
    n = 0;
  }
  const imports = [...out.keys()].map(k => "import " + k).join("\n");
  out.set("RegExpPropertyData", imports + "\n\n" + preamble +
    "def count : Nat := " + entries.length + "\n\ndef catalogue : Index :=\n  " +
    branch(0,entries.length,"  ") + "\n\nend " + ns + "\n");
  return out;
}

export function compare(older, entries) {
  const baseline = new Map(older.map(x => [x.names[0],x]));
  return entries.map(({ names, intervals }) => {
    const before = baseline.get(names[0]);
    if (!before) return { names, introduced: true, intervals };
    baseline.delete(names[0]);
    assert.deepEqual(names, before.names);
    const add = subtract(intervals,before.intervals);
    const remove = subtract(before.intervals,intervals);
    const changes = add.length || remove.length ? { add, remove } : {};
    return { names, ...changes };
  });
}

if (import.meta.main) {
  assert.equal(process.argv.length,5);
  const license = readFileSync(process.argv[4],"utf8");
  assert.equal(digest(license),"e7a93b009565cfce55919a381437ac4db883e9da2126fa28b91d12732bc53d96");
  const entries = load(process.argv[2],"17.0.0");
  const old = load(process.argv[3],"16.0.0");
  const files = entriesSource(entries,license);
  const properties = compare(old, entries);
  const data = { pins, license: license.trimEnd(), properties };
  for (const [name,source] of files) {
    writeFileSync(new URL("../lean/" + name + ".lean", import.meta.url),source);
  }
  writeFileSync(new URL("property-additions.json", import.meta.url),
    "{\n  \"pins\": " + JSON.stringify(data.pins) + ",\n  \"license\": " + JSON.stringify(data.license) +
    ",\n  \"properties\": [\n    " + properties.map(item => JSON.stringify(item)).join(",\n    ") + "\n  ]\n}\n");
  console.log([...files.keys()].join(" "));
  console.log(properties.length, "properties,", properties.filter(r=>r.introduced).length, "new,",
    properties.filter(r=>r.add).length, "changed");
}
