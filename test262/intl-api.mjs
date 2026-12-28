// Generate the signature inventory from the published ECMA-402 edition.
// node test262/intl-api.mjs ecma402-2026.html > lean/Test262IntlAPI.lean
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

export const digest = "40f6e57de4e284c6fddfd97c22c4a6b1956d01bee1bc5b2c849ca0bb711cf711";

export function signatures(html) {
  const ctors = [], methods = [], getters = [];
  const namespace = new Set(), seen = new Set();
  const headings = /<h1><span class="secnum">([0-9.]+)<\/span> (?:get )?Intl\..*?<\/h1>/g;
  for (const [heading,section] of html.matchAll(headings)) {
    const text = heading.replace(/<[^>]+>/g,"").slice(section.length+1);
    if (section.startsWith("8.2.")) {
      const [,name] = /^Intl\.(\w+) \( \. \. \. \)$/.exec(text);
      assert.ok(!namespace.has(name),name);
      namespace.add(name);
      continue;
    }
    if (/\.prototype(?:\.constructor| \[ %Symbol\.toStringTag% \])?$/.test(text)) continue;
    const match = /^(get )?(Intl(?:\.\w+)+)(?: \( (.*?)\))?$/.exec(text);
    assert.ok(match,text);
    const [,getter,path,args] = match;
    assert.ok(!seen.has(path),path);
    seen.add(path);
    const owner = path.split("."), key = owner.pop();
    if (getter) {
      assert.ok(owner.length === 3 && owner[2] === "prototype" && args === undefined,text);
      getters.push([owner[1],key]);
      continue;
    }
    assert.equal(typeof args,"string",text);
    const required = args.split("[")[0].trim();
    if (required) assert.match(required,/^\w+(?:, \w+)*$/);
    const entry = [owner,key,required ? required.split(",").length : 0];
    if (owner.length === 1 && namespace.has(key)) ctors.push(entry);
    else methods.push(entry);
  }
  assert.deepEqual(ctors.map(([,key]) => key),[...namespace]);
  for (const [owner] of methods) {
    if (owner.length > 1) assert.ok(namespace.has(owner[1]));
    assert.ok(owner.length <= 2 || (owner.length === 3 && owner[2] === "prototype"));
  }
  for (const [name] of getters) assert.ok(namespace.has(name));
  return {ctors,methods,getters};
}

// An ordinary receiver check may be used only when the algorithm starts
// with thisValue and RequireInternalSlot. Track the four optional legacy
// unwraps separately, including the identity of the variable being tested.
export function slotChecks(html,{methods,getters}) {
  const entries = new Set(getters.map(([f,k])=>"get Intl."+f+".prototype."+k));
  for (const [path,name] of methods) if (path.length === 3) entries.add([...path,name].join("."));
  const immediate = [], unwrap = [];
  const clauses = /<h1><span class="secnum">[0-9.]+<\/span> ((?:get )?Intl\.(\w+)\.prototype\.(\w+).*?)<\/h1>([\s\S]*?)<\/emu-clause>/g;
  for (const [,heading,family,key,body] of html.matchAll(clauses)) {
    if (!heading.startsWith("get ") && !heading.includes("(")) continue;
    const path = heading.replace(/<[^>]*>/g,"").split(" (")[0];
    assert.ok(entries.delete(path),path);
    const algorithm = body.match(/<emu-alg(?:\s[^>]*)?>([\s\S]*?)<\/emu-alg>/)?.[1];
    assert.ok(algorithm,path);
    const steps = algorithm.replace(/<[^>]*>/g,"").replace(/&nbsp;/g," ").replace(/\s+/g," ").trim();
    const first = steps.match(/^Let (\w+) be (?:the )?this value\./);
    assert.ok(first,path);
    const id = first[1];
    let suffix = steps.slice(first[0].length);
    const legacy = ["NumberFormat","DateTimeFormat"].includes(family) &&
      ["resolvedOptions","format"].includes(key);
    if (legacy) {
      const opt = "If the implementation supports the normative optional constructor mode of 4.3 Note 1, then"+
        "Set "+id+" to ? Unwrap"+family+"("+id+").";
      assert.ok(suffix.startsWith(opt),path);
      suffix = suffix.slice(opt.length);
    }
    assert.ok(suffix.startsWith("Perform ? RequireInternalSlot("+id+", [[Initialized"+family+"]])."),path);
    (legacy ? unwrap : immediate).push([family,key]);
  }
  assert.deepEqual([...entries],[]);
  return {immediate,unwrap};
}

export function generate(html) {
  assert.equal(createHash("sha256").update(html).digest("hex"),digest);
  const {ctors,methods,getters} = signatures(html);
  assert.deepEqual([ctors.length,methods.length,getters.length],[10,46,15]);
  const {immediate,unwrap} = slotChecks(html,{methods,getters});
  assert.deepEqual([immediate.length,unwrap.length],[46,4]);
  const q = JSON.stringify;
  const lines = ["import Test262Properties","",
    "/-! ECMA-402 (2026), §§8 and 10–19. Generated from https://tc39.es/ecma402/2026/",
    "by test262/intl-api.mjs. Arity counts parameters before the first optional",
    "argument. Keep constructors, callable methods and accessor slots separate. -/",
    "set_option backward.match.sparseCases false","",
    "namespace JsProof.Test262.IntlAPI","open Properties",""];
  const entries = xs => xs.map(([o,k,n]) => "⟨"+q(o)+","+q(k)+","+q(k)+","+n+"⟩").join(",\n    ");
  const by = (name,rows) => {
    lines.push("def "+name+" : String → Table");
    for (const [ctor,xs] of Map.groupBy(rows,([o]) => o[1] ?? "")) {
      lines.push("  | "+q(ctor)+" => [","    "+entries(xs)+"]");
    }
    lines.push("  | _ => []","");
  };
  lines.push("def constructors : Table := [","    "+entries(ctors)+"]","");
  by("methods",methods);
  lines.push("def getters : String → List String");
  for (const [family,xs] of Map.groupBy(getters,([name]) => name)) {
    lines.push("  | "+q(family)+" => "+q(xs.map(([,key]) => key)));
  }
  lines.push("  | _ => []","","-- These entries require the original receiver before coercing arguments.",
    "def immediate : String → List String");
  for (const [family,xs] of Map.groupBy(immediate,([name]) => name)) {
    lines.push("  | "+q(family)+" => "+q(xs.map(([,key]) => key)));
  }
  lines.push("  | _ => []","","end JsProof.Test262.IntlAPI","");
  return lines.join("\n");
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  process.stdout.write(generate(readFileSync(process.argv[2],"utf8")));
}
