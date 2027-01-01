// Parser failures carry a separate VM halt proof for each requested
// mode. Script modes share the same raw bytes. A Module and a raw Script
// each require their own grammar and single mode.
import assert from "node:assert/strict";

const early = new Set([
  "blocks", "unicodeSets", "iterations", "functions", "control", "lexicalErrors",
  "resourceErrors", "scopes", "rawErrors", "moduleErrors", "classErrors", "imports",
  "regexp", "bindings", "strings", "numerics", "names", "parse", "assignment",
]);

export function earlyNames(profile, modes) {
  assert.ok(early.has(profile), "missing early error profile " + profile);
  if (profile === "rawErrors") assert.deepEqual(modes, ["raw"]);
  else if (profile === "moduleErrors") assert.deepEqual(modes, ["module"]);
  else if (modes.length === 1) assert.ok(["sloppy", "strict"].includes(modes[0]));
  else assert.deepEqual(modes, ["sloppy", "strict"]);
  return [...modes, ...modes.map(mode => mode + "Stop")];
}

export function earlyCoverage(proofs) {
  const seen = new Set();
  const count = () => ({ files: 0, variants: 0 });
  const profiles = Object.fromEntries([...early].map(profile => [profile, count()]));
  const total = { ...count(), profiles };
  for (const { path, profile, modes, audit } of proofs) {
    if (!early.has(profile)) continue;
    assert.ok(!seen.has(path), "duplicate syntax rejection " + path);
    seen.add(path);
    const keys = Object.keys(audit);
    const id = keys[0]?.split(".")[0];
    assert.match(id, /^Case[0-9]+$/, path);
    assert.deepEqual(keys, earlyNames(profile, modes).map(k => id + "." + k), path);
    for (const key of keys)
      assert.deepEqual(audit[key], audit[key].length ? ["propext"] : [], key);
    for (const entry of [total, profiles[profile]]) {
      entry.files++;
      entry.variants += modes.length;
    }
  }
  return total;
}

export function scriptRejection(template, profile, namespace, modes) {
  earlyNames(profile, modes);
  assert.match(namespace, /^Negative(?:\.[a-zA-Z]+)?$/);
  const lines = template.split("\n").filter(line => {
    const tag = /^(?:theorem |#print axioms Case0\.)(sloppy|strict)(Hit|Stop)?\b/.exec(line);
    if (!tag) return true;
    if (!modes.includes(tag[1])) return false;
    return modes.length !== 2 || tag[1] !== "strict" || tag[2] !== "Hit";
  });
  let code = lines.join("\n");
  // A strict-only Script must read the strict form. When both modes
  // are requested, each family has a strictness preservation theorem.
  if (modes.length === 2) {
    code = code.replace("Negative.rejects_sound strictHit", "sloppy.strict")
      .replace("Early.detected strictHit", "Early.inherited sloppyHit");
  }
  return code.replaceAll("Negative.", namespace + ".");
}
