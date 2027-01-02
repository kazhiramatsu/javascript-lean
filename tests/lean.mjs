// Rebuild each profile in an empty import directory and audit exact Lean
// responses. No cached object files, sorry, native_decide or custom axioms.
import assert from "node:assert/strict";
import { resourceMeter } from "./lean-resources.mjs";
import { imports, schedule, independentChecks, modelRoot } from "./lean-schedule.mjs";
import { execFile, execFileSync } from "node:child_process";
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

function failed(error, name) {
  if (error instanceof assert.AssertionError) throw error;
  if (error.stdout) {
    const diagnostics = error.stdout.split("\n").filter(line => !line.startsWith("source "));
    // Lean also prints categorized diagnostics such as error(lean.unknownIdentifier).
    // A long sequence of audit lines can otherwise hide the real error.
    const start = diagnostics.findIndex(line => /\b(?:error|warning)(?:\([^)]+\))?:/.test(line));
    // Include the expected/actual terms below a kernel error, with bounds
    // for a batch containing a very long source or many diagnostics.
    console.error(start < 0 ? diagnostics.join("\n").slice(-2000)
      : diagnostics.slice(start, start + 24).join("\n").slice(0, 3000));
  }
  throw new Error("Lean failed in " + name + " (" + (error.signal ?? error.code ?? error.status) + ")");
}

// Discovery loads the entire selector graph in one interpreter after all
// build jobs have drained. Keep the smaller limit for every proof, audit
// and parallel build. The selector cannot produce proof receipts.
export function memoryLimit(args) {
  return args.length === 2 && args[0] === "--run" && args[1] === "test262/Suggest.lean"
    ? "-M4096" : "-M1300";
}

function session({ modules, tests = [], checks = [], onReady, measure = false, collectFailures = false }) {
  const timings = {};
  const axioms = new Map();
  const version = src("lean-toolchain").trim().split(":v").at(-1);
  const names = [...modules, ...tests];
  const files = new Map([...modules.map(n => [n,modelRoot(n)]), ...tests.map(n => [n,"tests"])]);
  assert.equal(files.size, names.length, "duplicate module in a single build");
  const dir = mkdtempSync(join(tmpdir(), "js-lean-"));
  let meter;
  function command(name, args, cwd) {
    const start = performance.now();
    const sample = meter?.sample(name);
    const [bin, ...argv] = [...(sample?.prefix ?? []), "lean",
      "-j1", memoryLimit(args), "-DwarningAsError=true", ...args];
    const options = {
      cwd, encoding: "utf8", maxBuffer: 16 * 1024 * 1024,
      env: { ...process.env, LEAN_PATH: dir, LEAN_NUM_THREADS: "1" },
    };
    function finish(output) {
      sample?.record();
      timings[name] = Math.round(performance.now() - start);
      return output;
    }
    return { bin, argv, options, finish };
  }

  function lean(name, args, input = "", cwd = root) {
    const { bin, argv, options, finish } = command(name, args, cwd);
    try {
      return finish(execFileSync(bin, argv, { ...options, input, stdio: ["pipe", "pipe", "inherit"] }));
    } catch (error) {
      failed(error, name);
    }
  }

  // The scheduler bounds outstanding processes. Wait for child output
  // and its private time report before releasing its dependents.
  async function child(name, args, cwd = root) {
    const { bin, argv, options, finish } = command(name, args, cwd);
    const output = await new Promise((resolve, reject) => {
      const proc = execFile(bin, argv, options, (error, stdout, stderr) => {
        if (stderr) process.stderr.write(stderr);
        if (error) reject(Object.assign(error, { stdout }));
        else resolve(stdout);
      });
      proc.stdin?.end();
    }).catch(error => failed(error, name));
    return finish(output);
  }

  function audit(name, output) {
    const file = "tests/" + name + ".lean";
    const expected = Array.from(src(file).matchAll(/^#print axioms (\S+)$/gm), m => m[1]);
    assert.ok(expected.length > 0);
    const lines = output.trimEnd().split("\n");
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

  function start() {
    if (measure) meter = resourceMeter(dir);
    copyFileSync(join(root, "lean-toolchain"), join(dir, "lean-toolchain"));
    const banner = lean("version", ["--version"]);
    assert.ok(banner.startsWith("Lean (version " + version + ", "), banner);
  }
  const file = name => files.get(name) + "/" + name + ".lean";
  const build = name => ["--root=" + files.get(name), "-o", join(dir, name + ".olean"), file(name)];
  function built(name, output, i) {
    assert.equal(output, "", name);
    onReady?.("modules", i + 1, names.length);
  }
  function audited(name, output, i) {
    audit(name, output);
    onReady?.("audits", i + 1, checks.length);
  }
  function result(extra) {
    return {
      ok: true, threads: 1, lean: version, node: process.version, modules, timingsMs: timings,
      audit: Object.fromEntries(axioms), ...(meter ? { usage: meter.report } : {}), ...extra,
    };
  }
  const tools = { lean, run, dir, root, src, axioms };
  return {
    close() { rmSync(dir, { recursive: true, force: true }); },
    serial(observe) {
      start();
      for (const [i,name] of names.entries()) built(name, lean(name, build(name)), i);
      for (const [i,name] of checks.entries()) audited(name, lean(name, ["tests/" + name + ".lean"]), i);
      return result(observe(tools));
    },
    async scheduled(jobs, observe) {
      start();
      const dependencies = imports(names, name => src(file(name)));
      await schedule(names, jobs, async name => {
        const output = await child(name, build(name));
        assert.equal(output, "", name);
      }, { dependencies, commit: (name, _, i) => built(name, "", i) });
      const review = independentChecks(collectFailures);
      await review.run(checks, jobs, name => child(name, ["tests/" + name + ".lean"]), {
        commit(name, output, i) {
          audit(name, output);
          if (!review.failed()) onReady?.("audits", i + 1, checks.length);
        },
      });
      const extra = await observe({ ...tools, child, review });
      review.requireSuccess();
      return result(extra);
    },
  };
}

export function check(options, observe) {
  const s = session(options);
  try {
    return s.serial(observe);
  } finally {
    s.close();
  }
}

export async function checkScheduled(options, jobs, observe) {
  const s = session(options);
  try {
    return await s.scheduled(jobs, observe);
  } finally {
    s.close();
  }
}
