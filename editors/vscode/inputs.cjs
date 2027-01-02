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
      if ((await fs.stat(spec)).size <= 65536) {
        schema = JSON.parse(await fs.readFile(spec, "utf8")).schema;
      }
    } catch { /* The CLI diagnoses malformed JSON. */ }
    const prefix = schema === "js-lean.values/1" ? ["values"]
      : schema === "js-lean.descent/1" || spec.endsWith(".descent.json") ? ["descent"] : [];
    args = [...prefix, "verify", active, "--spec", spec];
  }
  return { root, active, spec, args, relevant: file => file === active || choices.includes(file) };
}

function allowed(plan, file) {
  if (typeof file !== "string" || !path.isAbsolute(file)) return false;
  file = path.normalize(file);
  if (plan.active) return file === plan.active || file === plan.spec;
  return packageFile(plan.root, file) &&
    (file === plan.manifest || /\.m?js(?:\.contract\.json)?$/.test(file));
}

async function matches(file, receipt) {
  if (!receipt || typeof receipt.sha256 !== "string") return false;
  try {
    if ((await fs.lstat(file)).size !== receipt.bytes) return false;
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
  if (plan.manifest && !(await matches(plan.manifest, report.manifest))) return false;
  if (!Array.isArray(report.inputs) || !report.inputs.length) return false;
  if (plan.active && report.inputs.length !== 1) return false;
  for (const input of report.inputs) {
    if (typeof input.module !== "string") return false;
    const src = path.resolve(plan.root, input.module);
    const spec = plan.spec || src + ".contract.json";
    if (!allowed(plan, src) || !allowed(plan, spec) ||
        (plan.active && src !== plan.active) ||
        !(await matches(src, input.source)) || !(await matches(spec, input.spec))) return false;
  }
  return true;
}

module.exports = { plan, allowed, current };
