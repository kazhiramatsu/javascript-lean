// Reproduce the signature input from the published Stage 4 draft.
// Usage: node test262/temporal-api.mjs spec.html > lean/Test262TemporalAPI.lean
// This utility never reads Test262 or reflects on a JavaScript engine.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

export const digest = "e5423493d52ef5a4902e8d7a7770094d97ccb173669e9e6bd822d93ae063ff17";
const families = ["Now","Instant","PlainDate","PlainTime","PlainDateTime",
  "PlainYearMonth","PlainMonthDay","ZonedDateTime","Duration"];

export function signatures(html) {
  const rows = new Map(families.map(k => [k, { methods: new Map(), getters: [], ctor: undefined }]));
  const seen = new Set();
  for (const [heading,section] of html.matchAll(/<h1><span class="secnum">([0-9.]+)<\/span> (?:get )?Temporal\..*?<\/h1>/g)) {
    // Skip namespace cross-references and the ECMA-402 restatement of toLocaleString.
    if (!/^(?:[2-9]|10)(?:\.|$)/.test(section)) continue;
    const form = heading.replace(/<[^>]+>/g,"").slice(section.length+1);
    const match = /^(get )?Temporal\.(\w+)(\.prototype)?(?:\.(\w+))?(?: \( (.*?)\))?$/.exec(form);
    if (!match) {
      assert.match(form, / Objects$|^Temporal\.Instant range$|\[ %Symbol\.toStringTag% \]$/);
      continue;
    }
    const [,getter,family,proto,key,args] = match;
    const row = rows.get(family);
    assert.ok(row, form);
    if (!getter && args === undefined) {
      assert.ok((proto && (!key || key === "constructor")) || family === "Now", form);
      continue;
    }
    const path = form.split(" (")[0].replace(/^get /,"");
    assert.ok(!seen.has(path),path);
    seen.add(path);
    if (getter) {
      assert.ok(proto && key && args === undefined);
      row.getters.push(key);
      continue;
    }
    const required = args.split("[")[0].trim();
    if (required) assert.match(required,/^\w+(?:, \w+)*$/);
    const arity = required ? required.split(",").length : 0;
    if (!key) {
      assert.ok(!proto && family !== "Now");
      row.ctor = arity;
      continue;
    }
    const group = (proto ? "instance " : "static ") + arity;
    if (!row.methods.has(group)) row.methods.set(group,[]);
    row.methods.get(group).push(key);
  }
  return rows;
}

// The proof for failed calls depends on the *first* abrupt operation.
// If a new draft starts processing options first, we must revisit the
// model even when none of the function signatures have changed.
export function validateReceivers(html, rows) {
  const needed = new Set();
  for (const [owner,row] of rows) {
    for (const key of row.getters) needed.add("get Temporal."+owner+".prototype."+key);
    for (const [group,keys] of row.methods)
      if (group.startsWith("instance ")) for (const key of keys)
        needed.add("Temporal."+owner+".prototype."+key);
  }
  const total = needed.size;
  let unconditional = 0;
  const clauses = /<h1><span class="secnum">(?:[2-9]|10)\.[0-9.]+<\/span> ((?:get )?Temporal\.(\w+)\.prototype\.(\w+).*?)<\/h1>([\s\S]*?)<\/emu-clause>/g;
  for (const [,heading,owner,key,body] of html.matchAll(clauses)) {
    const path = heading.replace(/<[^>]*>/g,"").split(" (")[0];
    if (!heading.startsWith("get ") && !heading.includes("(")) continue;
    assert.ok(needed.delete(path),path);
    const algorithm = body.match(/<emu-alg(?:\s[^>]*)?>([\s\S]*?)<\/emu-alg>/)?.[1];
    assert.ok(algorithm,path);
    const steps = algorithm.replace(/<[^>]*>/g,"").replace(/&nbsp;/g," ").replace(/\s+/g," ").trim();
    if (key === "valueOf") {
      assert.ok(!path.startsWith("get "),path);
      assert.match(steps,/^Throw a TypeError exception\.$/,path);
      unconditional++;
    } else {
      const start = steps.match(/^Let (\w+) be the this value\.Perform \? RequireInternalSlot\(\1, \[\[InitializedTemporal(\w+)\]\]\)\./);
      assert.equal(start?.[2],owner.replace(/^Plain/,""),path);
    }
  }
  assert.deepEqual([...needed],[]);
  return { checked:total-unconditional, unconditional };
}

function batches(names) {
  const chunks = [];
  for (let i = 0; i < names.length; i += 5) chunks.push(JSON.stringify(names.slice(i,i+5)));
  return chunks;
}

export function emit(rows) {
  const lines = ["import Test262Properties", "",
    "/-! Temporal Stage 4, 21 December 2026, §§2–10.",
    "Generated from https://tc39.es/proposal-temporal/ by test262/temporal-api.mjs.",
    "Expected argument counts stop at the first optional parameter. Keep",
    "constructors, ordinary methods and getter-only properties disjoint. -/",
    "set_option backward.match.sparseCases false", "",
    "namespace JsProof.Test262.TemporalAPI", "open Properties", "",
    "def constructors : Table := ["];
  const entries = [];
  for (const [family,row] of rows) {
    if (family === "Now") { assert.equal(row.ctor,undefined); continue; }
    assert.ok(Number.isInteger(row.ctor));
    entries.push('  ⟨["Temporal"],"'+family+'","'+family+'",'+row.ctor+'⟩');
  }
  lines.push(entries.join(",\n")+"]", "",
    "private def named (holder : List String) (n : Nat) (names : List String) : Table :=",
    "  names.map fun name => ⟨holder,name,name,n⟩", "",
    "def methods : String → Table");
  for (const [family,row] of rows) {
    const blocks = [];
    for (const [group,names] of row.methods) {
      const [kind,n] = group.split(" ");
      const path = ["Temporal",family];
      if (kind === "instance") path.push("prototype");
      for (const keys of batches(names)) blocks.push("    named "+JSON.stringify(path)+" "+n+" "+keys);
    }
    lines.push('  | "'+family+'" =>',blocks.join(" ++\n"));
  }
  lines.push("  | _ => []", "", "def getters : String → List String");
  for (const [family,row] of rows)
    if (row.getters.length) lines.push('  | "'+family+'" =>',"    "+batches(row.getters).join(" ++\n    "));
  lines.push("  | _ => []", "", "end JsProof.Test262.TemporalAPI","");
  return lines.join("\n");
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const html = readFileSync(process.argv[2]);
  assert.equal(createHash("sha256").update(html).digest("hex"),digest,"unexpected draft");
  const rows = signatures(html.toString());
  assert.deepEqual(validateReceivers(html.toString(),rows),{ checked:193, unconditional:8 });
  process.stdout.write(emit(rows));
}
