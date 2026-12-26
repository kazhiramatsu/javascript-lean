// Build a candidate method inventory solely from the published edition.
// The original HTML is a developer input, outside the CI trust boundary.
// Usage: node test262/derive.mjs PATH-TO-ECMA262-16-HTML
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";
const raw = readFileSync(process.argv[2]);
assert.equal(createHash("sha256").update(raw).digest("hex"),
  "6a28f9423133ed7b7c59a40baf620c2740f12f0bc9c251042f2a85b9cc5ed713");
const standard = raw.toString("utf8");
const plain = s => s.replace(/<[^>]*>/g, " ").replace(/\s+/g, " ").trim();

// ECMA-262, 16th edition, §18. Count required positional parameters unless
// the clause explicitly overrides length. Exclude normative-optional §20.1.3.9.
const methods = [];
for (const m of standard.matchAll(/<h1><span class="secnum">([\d.]+)<\/span> (.+?)<\/h1>/g)) {
  const [,section, heading] = m;
  const chapter = Number(section.split(".")[0]);
  if (chapter < 20 || chapter > 28 || section.startsWith("20.1.3.9.")) continue;
  const pattern = /^([A-Za-z]+)(\.prototype)?\.([A-Za-z][A-Za-z0-9]+) \((.*)\)$/;
  const fields = pattern.exec(plain(heading));
  if (!fields) continue;
  const [,root,prototype = "",key,params] = fields;
  const owner = root + prototype;
  const required = params.split("[", 1)[0].split(",")
    .map(x => x.trim()).filter(x => x && !x.startsWith("..."));
  const text = plain(standard.slice(m.index, standard.indexOf("</emu-clause>", m.index)));
  const override = /The "length" property of this (?:function|method) is (\d+) 𝔽/.exec(text);
  const length = override ? Number(override[1]) : required.length;
  // §24.2.4.13 gives the alias the same function identity as values.
  const name = section === "24.2.4.13" ? "values" : key;
  methods.push({ section, root, owner, key, name, length });
}
assert.equal(new Set(methods.map(m => m.owner + "." + m.key)).size, methods.length);
if (process.argv[3] === "--json") {
  console.log(JSON.stringify(methods));
  process.exit(0);
}

const lines = [
  "import Test262Properties",
  "",
  "/-! ECMA-262, 16th edition, §§18 and 20–28. These are initial intrinsic",
  "signatures, independent of the test corpus and of engine observations.",
  "See test262/derive.mjs. The small Reflect table lives in Test262Properties. -/",
  "set_option backward.match.sparseCases false",
  "namespace JsProof.Test262.Properties",
  "",
  "private def named (owner : List String) (arity : Nat) (keys : List String) : Table :=",
  "  keys.map fun key => ⟨owner, key, key, arity⟩",
  "",
  "def standard : String → Table",
];
const list = strings => "[" + strings.map(s => JSON.stringify(s)).join(", ") + "]";
for (const [root, entries] of Object.entries(Object.groupBy(methods, m => m.root))) {
  if (root === "Reflect") {
    lines.push('  | "Reflect" => reflect');
    continue;
  }
  lines.push("  | " + JSON.stringify(root) + " =>");
  const groups = [];
  for (const [owner, items] of Object.entries(Object.groupBy(entries, m => m.owner))) {
    const path = list(owner.split("."));
    for (const [arity, family] of Object.entries(Object.groupBy(items, m => m.length))) {
      const keys = family.filter(m => m.key === m.name).map(m => m.key);
      while (keys.length) groups.push("    named " + path + " " + arity + " " + list(keys.splice(0, 4)));
      for (const m of family.filter(m => m.key !== m.name)) {
        groups.push("    [⟨" + path + ', "' + m.key + '", "' + m.name + '", ' + arity + "⟩]");
      }
    }
  }
  lines.push(groups.join(" ++\n"));
}
lines.push("  | _ => []", "",
  "-- Select by global name alone. Both an unknown family and an ambiguous",
  "-- method lookup prevent a proof, regardless of the proposed descriptor.",
  "def family : List Statement → Table",
  "  | s :: _ => match s.target with",
  "    | owner :: _ => standard owner",
  "    | _ => []",
  "  | _ => []", "",
  "end JsProof.Test262.Properties");
console.log(lines.join("\n"));
