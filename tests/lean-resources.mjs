// Optional, per-process OS measurements. Keep time's report in the private
// build directory so it cannot enter the stream of Lean proof receipts.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";

const time = "/usr/bin/time";

export function parseUsage(system, raw) {
  assert.ok(system === "linux" || system === "darwin");
  function field(re) {
    const rows = [...raw.matchAll(re)];
    assert.equal(rows.length, 1, "missing or duplicate timing field");
    return Number(rows[0][1].replace(",", "."));
  }
  const rssBytes = system === "linux" ? field(/^rss (\d+)$/gm) * 1024
    : field(/^[ \t]*(\d+)[ \t]+maximum resident set size$/gm);
  const userMs = Math.round(field(/^user (\d+(?:[.,]\d+)?)$/gm) * 1000);
  const systemMs = Math.round(field(/^sys (\d+(?:[.,]\d+)?)$/gm) * 1000);
  assert.ok(Number.isSafeInteger(rssBytes) && rssBytes > 0);
  assert.ok(Number.isSafeInteger(userMs) && Number.isSafeInteger(systemMs));
  return { rssBytes, userMs, systemMs };
}

export function resourceMeter(dir) {
  const system = process.platform;
  if (!["darwin","linux"].includes(system) || !existsSync(time)) return null;
  if (system === "linux") {
    const probe = spawnSync(time, ["--version"], { encoding: "utf8" });
    if (probe.status || !/GNU Time/i.test(probe.stdout ?? "")) return null;
  }
  let next = 0;
  const options = system === "linux" ? ["-f", "rss %M\nuser %U\nsys %S"] : ["-lp"];
  const report = { system, arch: process.arch, commands: {} };
  return {
    sample(name) {
      // Concurrent invocations must never overwrite another command's sample.
      const out = join(dir, "usage-" + next++ + ".txt");
      return {
        prefix: [time, ...options, "-o", out],
        record() {
          assert.ok(!Object.hasOwn(report.commands,name), "duplicate Lean command " + name);
          report.commands[name] = parseUsage(system, readFileSync(out,"utf8"));
        },
      };
    },
    report,
  };
}
