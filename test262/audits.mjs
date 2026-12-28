// Run each file in two distinct clean workers when possible. Never split
// the theorems printed by one Lean process. Bytes give a deterministic
// weight without trusting timings from a previous build.
import assert from "node:assert/strict";

export function auditManifest(checks, read) {
  const audit = [], owners = new Map(), seen = new Set();
  const groups = checks.map(name => {
    assert.ok(!seen.has(name), "duplicate audit file " + name);
    seen.add(name);
    const source = read("tests/" + name + ".lean");
    const start = audit.length;
    for (const [,key] of source.matchAll(/^#print axioms (\S+)$/gm)) {
      assert.match(key, /^JsProof\./, name);
      if (owners.has(key)) assert.fail("duplicate audited theorem " + key +
        " in " + owners.get(key) + " and " + name);
      owners.set(key,name);
      audit.push(key);
    }
    assert.ok(audit.length > start, "empty audit file " + name);
    return { name, start, end: audit.length, bytes: Buffer.byteLength(source) };
  });
  return { groups, audit };
}

export function auditShare({ groups, audit }, worker, workers) {
  assert.ok(Number.isSafeInteger(workers) && workers >= 1 && workers <= 128);
  assert.ok(Number.isSafeInteger(worker) && worker >= 0 && worker < workers);
  const loads = Array(workers).fill(0);
  const ids = loads.map((_, i) => i);
  const selected = new Set();
  for (const group of groups.toSorted((a,b) => b.bytes - a.bytes || a.start - b.start)) {
    ids.sort((a,b) => loads[a] - loads[b] || a - b);
    for (const id of ids.slice(0, 2)) {
      loads[id] += group.bytes;
      if (id === worker) selected.add(group.name);
    }
  }
  const share = groups.filter(g => selected.has(g.name));
  return { checks: share.map(g => g.name), audit: share.flatMap(g => audit.slice(g.start,g.end)) };
}

// Per-worker validation checks exact assignment, order and the whitelist.
// Also require the intended number of copies and identical dependencies.
// Restore source order for stable reports across different worker counts.
export function mergeAudits(expected, parts) {
  const values = new Map(), copies = new Map();
  for (const part of parts) {
    for (const [key,axioms] of Object.entries(part.audit)) {
      if (values.has(key)) assert.deepEqual(axioms, values.get(key), "inconsistent dependencies for " + key);
      values.set(key, axioms);
      copies.set(key, (copies.get(key) ?? 0) + 1);
    }
  }
  assert.equal(values.size, expected.audit.length, "wrong number of audited theorems");
  return Object.fromEntries(expected.audit.map(key => {
    assert.equal(copies.get(key), Math.min(2,parts.length), "wrong audit count for " + key);
    return [key,values.get(key)];
  }));
}
