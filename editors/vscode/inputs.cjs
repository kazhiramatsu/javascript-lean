"use strict";
const fs = require("node:fs/promises");
const path = require("node:path");
const { createHash } = require("node:crypto");

async function exists(filename) {
  try {
    return (await fs.stat(filename)).isFile();
  } catch (error) {
    if (error.code === "ENOENT") return false;
    throw error;
  }
}

function under(root, filename) {
  const rel = path.relative(root, filename);
  return rel && !rel.startsWith(".." + path.sep) && rel !== ".." && !path.isAbsolute(rel);
}

function packageFile(root, filename) {
  if (!under(root, filename)) return false;
  const parts = path.relative(root, filename).split(path.sep);
  if (parts.includes(".git") || parts.includes("node_modules")) return false;
  return !filename.endsWith(".DS_Store");
}

// Discovery supplies candidate file pairs only. Lean parses every import
// and rejects missing, additional, malformed and out-of-scope modules.
async function readSmallFile(file) {
  const info = await fs.lstat(file);
  if (!info.isFile() || info.size > 65536) return "";
  return fs.readFile(file, "utf8");
}

async function linkedPlan(active, spec, choices, schema) {
  const first = await readSmallFile(active);
  if (schema !== "js-lean.map-contract/1" &&
      !/^[ \t\n\r]*import(?![A-Za-z0-9_$])/.test(first)) return;
  const root = path.dirname(active);
  const pairs = new Map([[active, spec]]);
  const watched = new Set([active, ...choices]);
  // Only the leading named-import grammar, with explicit sibling files.
  // The queue is the insertion order of the map. Cycles add no new pairs.
  const header = /[ \t\n\r]*import[ \t\n\r]*\{[A-Za-z0-9_$, \t\n\r]+\}[ \t\n\r]*from[ \t\n\r]*(["'])\.\/([A-Za-z0-9_$.-]+\.m?js)\1[ \t\n\r]*;/y;
  for (const source of pairs.keys()) {
    const text = source === active ? first : await readSmallFile(source);
    header.lastIndex = 0;
    let match;
    while ((match = header.exec(text))) {
      const sibling = path.join(root, match[2]);
      if (watched.has(sibling)) continue;
      const contract = sibling.replace(/\.m?js$/, ".spec.json");
      watched.add(sibling);
      watched.add(contract);
      // Leave incomplete edges to the verifier's missing-module diagnostic.
      if (await exists(sibling) && await exists(contract)) {
        pairs.set(sibling, contract);
      }
    }
  }
  return { root, active, pairs, args: ["linked", "verify", ...[...pairs].flat()],
    relevant: file => watched.has(file) };
}

// Flow's single-file reader has no contract, proof or import discovery.
function parsePlan(active, folder) {
  if (!path.isAbsolute(active) || !under(folder, active) || !/\.m?js$/.test(active)) {
    throw Error("Open a saved .js or .mjs file in this workspace folder.");
  }
  return { root: path.dirname(active), active, parseOnly: true,
    args: ["flow", "parse", active], relevant: file => file === active };
}

// The reader has its own receipt and never returns a counterexample.
function parseResult(code, result) {
  if (result?.schema !== "js-lean.flow-parse/1" || result.profile !== "flow-reader-v1" ||
      result.command !== "parse" || result.mode !== "strict-module" || result.goal !== null ||
      result.executedTrustedProof !== false || result.behaviorProved !== false ||
      result.prefixSafetyProved !== false || result.terminationProved !== false) return false;
  if (code === 0) {
    return result.status === "parsed" && result.ok === true && !result.diagnostics?.length &&
      result.coverage?.modules === 1 && Number.isSafeInteger(result.coverage.functions) &&
      result.coverage.functions > 0;
  }
  return code === 2 && result.ok === false && ["rejected", "unknown"].includes(result.status) &&
    Array.isArray(result.diagnostics) && result.diagnostics.length > 0 &&
    result.diagnostics.every(d => typeof d?.message === "string" && d.kind !== "counterexample");
}

// Only choose verifier profiles that treat the submitted files as data.
async function plan(active, folder, asPackage) {
  if (asPackage) {
    let root = path.dirname(active);
    while (root === folder || under(folder, root)) {
      const manifest = path.join(root, "package.json");
      if (await exists(manifest)) {
        return { root, manifest, args: ["package", "verify", root],
          relevant: filename => packageFile(root, filename) };
      }
      if (root === folder) break;
      root = path.dirname(root);
    }
    throw Error("No package.json found in this workspace folder.");
  }
  if (!/\.(?:js|mjs)$/.test(active)) {
    throw Error("Open a .js or .mjs file first.");
  }
  const root = path.dirname(active);
  const base = active.slice(0, active.lastIndexOf("."));
  const choices = [active + ".contract.json", base + ".contract.json",
    base + ".spec.json", base + ".descent.json"];
  const found = [];
  for (const file of choices) if (await exists(file)) found.push(file);
  if (found.length !== 1) {
    throw Error(found.length
      ? "Multiple contracts found. Keep one contract for this file."
      : "No contract found. Add a .contract.json or .spec.json file alongside the JavaScript.");
  }
  const spec = found[0];
  let args;
  if (spec.endsWith(".contract.json")) {
    args = ["artifact", "verify", active, spec];
  } else {
    // Select the checker. Only js-proof decides whether this input is valid.
    let schema;
    try {
      schema = JSON.parse(await readSmallFile(spec)).schema;
    } catch { /* The CLI diagnoses malformed JSON. */ }
    const prefix = schema === "js-lean.values/1" ? ["values"]
      : schema === "js-lean.descent/1" || spec.endsWith(".descent.json") ? ["descent"] : [];
    if (!prefix.length) {
      const linked = await linkedPlan(active, spec, choices, schema);
      if (linked) return linked;
    }
    args = [...prefix, "verify", active, "--spec", spec];
  }
  return { root, active, spec, args, relevant: file => file === active || choices.includes(file) };
}

// The picker only selects a route and output. js-proof independently
// validates the manifest (including duplicate keys) and their contents.
async function routes(request) {
  let entries;
  try {
    entries = JSON.parse(await readSmallFile(request.manifest)).exports;
  } catch { /* Report the same actionable input error below. */ }
  if (typeof entries === "string") return ["."];
  if (entries && typeof entries === "object" && !Array.isArray(entries) &&
      Object.keys(entries).length && Object.values(entries).every(s => typeof s === "string") &&
      Object.keys(entries).every(k => k === "." || k.startsWith("./"))) {
    return Object.keys(entries).sort();
  }
  throw Error("Expected a direct export or a map of package subpaths. Check package.json.");
}

function compare(request, folder, emitted, subpath) {
  if (!under(folder, emitted) || !/\.(?:js|mjs)$/.test(emitted)) {
    throw Error("Choose a .js or .mjs output in this workspace folder.");
  }
  if (under(request.root, emitted)) {
    throw Error("Choose an output outside the package. Each JavaScript file inside it is a source module.");
  }
  return {
    ...request, emitted, subpath,
    args: [...request.args, "--emitted", emitted, "--subpath", subpath],
    relevant: file => file === emitted || request.relevant(file)
  };
}

function allowed(plan, file) {
  if (typeof file !== "string" || !path.isAbsolute(file)) return false;
  file = path.normalize(file);
  if (plan.emitted === file) return true;
  if (plan.pairs) return plan.pairs.has(file) || [...plan.pairs.values()].includes(file);
  if (plan.active) return file === plan.active || file === plan.spec;
  return packageFile(plan.root, file) &&
    (file === plan.manifest || /\.m?js(?:\.contract\.json)?$/.test(file));
}

async function matches(file, receipt) {
  if (!receipt || typeof receipt.sha256 !== "string") return false;
  try {
    const info = await fs.lstat(file);
    if (!info.isFile() || info.size !== receipt.bytes) return false;
    const data = await fs.readFile(file);
    return createHash("sha256").update(data).digest("hex") === receipt.sha256;
  } catch {
    return false;
  }
}

// Use the hashes of every checked input, including private helpers. A change
// to a different module can invalidate the result for an unchanged caller.
async function current(plan, report) {
  if (report.inputOrigin && report.inputOrigin !== "current") return false;
  if (plan.parseOnly) {
    if (report.module !== path.basename(plan.active) ||
        !Array.isArray(report.sources) || report.sources.length !== 1) return false;
    const [source] = report.sources;
    return source?.module === report.module && matches(plan.active, {
      bytes: source.sourceBytes, sha256: source.sourceSha256
    });
  }
  if (plan.manifest && !(await matches(plan.manifest, report.manifest))) return false;
  if (plan.emitted &&
      (!report.emitted?.equivalent || report.emitted.module !== path.basename(plan.emitted) ||
       report.emitted.subpath !== plan.subpath || !(await matches(plan.emitted, report.emitted)))) return false;
  if (!Array.isArray(report.inputs) || !report.inputs.length) return false;
  if (plan.pairs && (report.profile !== "linked-bigint-v1" ||
      report.entry !== path.basename(plan.active))) return false;
  if (plan.active && report.inputs.length !== (plan.pairs?.size ?? 1)) return false;
  const seen = new Set();
  for (const input of report.inputs) {
    if (typeof input.module !== "string") return false;
    const src = path.resolve(plan.root, input.module);
    if (src === plan.emitted || seen.has(src)) return false;
    seen.add(src);
    const spec = plan.pairs ? plan.pairs.get(src) : plan.spec || src + ".contract.json";
    if (!allowed(plan, src) || !allowed(plan, spec) ||
        (!plan.pairs && plan.active && src !== plan.active) ||
        !(await matches(src, input.source)) || !(await matches(spec, input.spec))) return false;
  }
  return true;
}

module.exports = { parsePlan, parseResult, plan, routes, compare, allowed, current };
