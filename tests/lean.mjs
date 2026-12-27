// Rebuild each profile in an empty import directory and audit exact Lean
// responses. No cached object files, sorry, native_decide or custom axioms.
import assert from "node:assert/strict";
import { resourceMeter } from "./lean-resources.mjs";
import { execFileSync } from "node:child_process";
import { copyFileSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("..", import.meta.url));
const src = file => readFileSync(join(root, file), "utf8");

export function axiomList(signature, line) {
  const plain = "'" + signature + "' does not depend on any axioms";
  const ext = "'" + signature + "' depends on axioms: [propext]";
  assert.ok(line === plain || line === ext, "unexpected audit result for " + signature + " — " + line);
  return line === plain ? [] : ["propext"];
}

export function check({ modules, tests = [], checks = [], onReady, measure = false }, observe) {
  const timings = {};
  const axioms = new Map();
  const dir = mkdtempSync(join(tmpdir(), "js-lean-"));

  let meter;
  function lean(name, args, input = "", cwd = root) {
    const start = performance.now();
    try {
      const [bin, ...argv] = [...(meter?.prefix ?? []), "lean",
        "-j1", "-M1300", "-DwarningAsError=true", ...args];
      const output = execFileSync(bin, argv, {
        cwd, input, encoding: "utf8", maxBuffer: 16 * 1024 * 1024,
        env: { ...process.env, LEAN_PATH: dir, LEAN_NUM_THREADS: "1" },
        stdio: ["pipe", "pipe", "inherit"],
      });
      meter?.record(name);
      return output;
    } catch (error) {
      if (error instanceof assert.AssertionError) throw error;
      if (error.stdout) {
        const diagnostics = error.stdout.split("\n").filter(line => !line.startsWith("source "));
        console.error(diagnostics.filter(line => /error:|warning:/.test(line)).slice(0, 10).join("\n")
          || diagnostics.join("\n").slice(-2000));
      }
      throw new Error("Lean failed in " + name + " (" + (error.signal ?? error.code ?? error.status) + ")");
    } finally {
      timings[name] = Math.round(performance.now() - start);
    }
  }

  function audit(name) {
    const file = "tests/" + name + ".lean";
    const expected = Array.from(src(file).matchAll(/^#print axioms (\S+)$/gm), m => m[1]);
    assert.ok(expected.length > 0);
    const lines = lean(name, [file]).trimEnd().split("\n");
    assert.equal(lines.length, expected.length, name);
    for (const [i, signature] of expected.entries()) {
      assert.ok(!axioms.has(signature), "duplicate audit entry " + signature);
      axioms.set(signature, axiomList(signature, lines[i]));
    }
  }

  function run(name, lines) {
    const rows = lean(name, ["--run", "tests/" + name + ".lean"], lines.join("\n") + "\n");
    return rows.trimEnd().split("\n");
  }

  try {
    if (measure) meter = resourceMeter(dir);
    copyFileSync(join(root, "lean-toolchain"), join(dir, "lean-toolchain"));
    const version = src("lean-toolchain").trim().split(":v").at(-1);
    const banner = lean("version", ["--version"]);
    assert.ok(banner.startsWith("Lean (version " + version + ", "), banner);
    let built = 0;
    const total = modules.length + tests.length;
    for (const [folder, names] of [["lean", modules], ["tests", tests]]) {
      for (const name of names) {
        const output = lean(name, ["--root=" + folder, "-o", join(dir, name + ".olean"),
          folder + "/" + name + ".lean"]);
        assert.equal(output, "", name);
        built++;
        onReady?.("modules", built, total);
      }
    }
    for (const [i,name] of checks.entries()) {
      audit(name);
      onReady?.("audits", i + 1, checks.length);
    }
    const extra = observe({ lean, run, dir, root, src, axioms });
    return {
      ok: true, threads: 1, lean: version, node: process.version, modules, timingsMs: timings,
      audit: Object.fromEntries(axioms), ...(meter ? { usage: meter.report } : {}), ...extra,
    };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}
