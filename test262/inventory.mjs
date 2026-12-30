// The inventory never evaluates test code. Include every non-fixture file,
// regardless of extension or the current proof profiles.
import assert from "node:assert/strict";
import { kernelLocalePaths } from "./intl-native.mjs";
import { proposalPaths } from "./iterator-unavailable.mjs";
import { isUtf8 } from "node:buffer";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync,
  renameSync, rmSync } from "node:fs";
import { basename, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { cyclePath } from "./import-cycle.mjs";
import { parse } from "yaml";

export const project = fileURLToPath(new URL("..", import.meta.url));
export const pin = JSON.parse(readFileSync(join(project, "test262/pin.json")));
export const sha256 = bytes => createHash("sha256").update(bytes).digest("hex");

export const concatLimit = "test/built-ins/Array/prototype/concat/arg-length-near-integer-limit.js";

export const rejectedClosePath = "test/built-ins/Array/fromAsync/mapfn-throws-close-rejection-not-masked.js";

export const shadowConfigPath = "test/built-ins/ShadowRealm/prototype/evaluate/globalthis-config-only-properties.js";

// The ShadowRealm descriptor enumeration, parser probes, a module cycle
// and an async close did not return
// usable engine results. The same exclusion applies to unavailable
// proposal methods, independently of the editable target lists.
export const noDiagnostic = Object.freeze(["await-using", "using"].flatMap(kind =>
  ["array", "object"].map(pattern => "test/language/statements/" + kind + "/syntax/" +
    kind + "-invalid-" + pattern + "bindingpattern-after-bindingidentifier.js")).concat(cyclePath,rejectedClosePath,proposalPaths,shadowConfigPath,kernelLocalePaths));

function fetchArchive(url, path) {
  execFileSync("curl", ["-q", "--proto", "=https", "--fail", "--location",
    "--retry", "2", "--max-time", "360", "--silent", "--show-error", url, "-o", path]);
}

// Only the compressed input may be shared across runs. Never extract an
// unverified cache entry or publish a partially downloaded archive.
export function verifiedArchive(cache, scratch, source, fetch = fetchArchive) {
  assert.match(source.revision, /^[0-9a-f]{40}$/);
  assert.match(source.archiveSha256, /^[0-9a-f]{64}$/);
  const path = join(cache, "source.tar.gz");
  if (existsSync(path) && sha256(readFileSync(path)) === source.archiveSha256) return path;
  const file = join(scratch, "download.tar.gz");
  fetch("https://codeload.github.com/tc39/test262/tar.gz/" + source.revision, file);
  assert.equal(sha256(readFileSync(file)), source.archiveSha256, "unexpected Test262 archive");
  renameSync(file, path);
  return path;
}

export function checkout() {
  // A local checkout is convenient for offline runs. Verify its complete
  // test/ and harness/ trees by content just like the downloaded snapshot.
  if (process.env.TEST262_ROOT) return resolve(process.env.TEST262_ROOT);
  const cache = join(project, "target/test262");
  const name = "test262-" + pin.revision;
  const path = join(cache, name);
  if (existsSync(path)) return path;
  mkdirSync(cache, { recursive: true });
  const dir = mkdtempSync(join(cache, "fetch-"));
  try {
    const archive = verifiedArchive(cache, dir, pin);
    execFileSync("tar", ["-xzf", archive, "-C", dir,
      name + "/test", name + "/harness", name + "/LICENSE"]);
    renameSync(join(dir, name), path);
    return path;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const knownFlags = new Set(["noStrict", "onlyStrict", "module", "raw", "async",
  "generated", "CanBlockIsTrue", "CanBlockIsFalse"]);

export function modes(flags) {
  for (const flag of flags) assert.ok(knownFlags.has(flag), "unknown flag " + flag);
  assert.ok(!(flags.includes("CanBlockIsTrue") && flags.includes("CanBlockIsFalse")));
  const settings = flags.filter(flag => ["module", "noStrict", "onlyStrict"].includes(flag));
  assert.ok(settings.length <= 1);
  if (flags.includes("module")) return ["module"];
  if (flags.includes("raw")) {
    assert.equal(settings.length, 0);
    return ["raw"];
  }
  if (flags.includes("onlyStrict")) return ["strict"];
  if (flags.includes("noStrict")) return ["sloppy"];
  return ["sloppy", "strict"];
}

export function metadata(source, path) {
  const match = /\/\*---([\s\S]*?)---\*\//.exec(source);
  assert.ok(match, "missing frontmatter in " + path);
  // A file explicitly tests bare CR. Normalize YAML alone, never the JS bytes.
  const meta = parse(match[1].replace(/\r\n?/g, "\n"), {
    maxAliasCount: 0, prettyErrors: false, logLevel: "error",
  });
  const { flags = [], features = [], includes = [], negative } = meta;
  for (const field of [flags, features, includes]) {
    assert.ok(Array.isArray(field) && field.every(f => typeof f === "string" && f), path);
  }
  if (negative !== undefined) {
    assert.ok(["parse", "resolution", "runtime"].includes(negative.phase), path);
    assert.ok(typeof negative.type === "string" && negative.type, path);
  }
  const harness = flags.includes("raw") ? [] : ["assert.js", "sta.js",
    ...(flags.includes("async") ? ["doneprintHandle.js"] : []), ...includes];
  return {
    path, section: path.split("/")[1], modes: modes(flags), flags, features, includes,
    harness, phase: negative?.phase ?? "positive", type: negative?.type ?? null,
  };
}

function tree(dir, root, expected, visit) {
  const files = readdirSync(join(dir, root), { recursive: true, withFileTypes: true })
    .filter(d => !d.isDirectory()).map(d => {
      assert.ok(d.isFile(), "unexpected symlink or device in " + root);
      return join(d.parentPath, d.name).slice(dir.length + 1).replaceAll("\\", "/");
    }).sort();
  const h = createHash("sha256");
  for (const path of files) {
    const bytes = readFileSync(join(dir, path));
    const digest = sha256(bytes);
    h.update(path + "\0" + digest + "\n");
    visit(path, bytes, digest);
  }
  assert.equal(h.digest("hex"), expected, "unexpected " + root + " tree");
  return files.length;
}

export function inventory(dir = checkout()) {
  const files = new Map(), harness = new Map(), auxiliary = new Map();
  const helpers = tree(dir, "harness", pin.harnessSha256, (path, bytes) => {
    assert.ok(isUtf8(bytes), path);
    harness.set(path.slice("harness/".length), bytes.toString("utf8"));
  });
  // The Intl call proof follows the ordered roster in testWithIntlConstructors.
  assert.equal(sha256(harness.get("testIntl.js")),
    "59e38bb88aef3e5135055e3abe85c136d01254e002bb21ad320791b2fb2b0009",
    "review the Intl constructor roster before changing the inventory pin");
  // The speed-unit proof models the prefix and suffix positions used by getUnitSeparators.
  assert.equal(sha256(harness.get("testIntlNumberFormat.js")),
    "d2e52c1e2f37d67b3dce488e7da63d32ce35b9a0adb594fc060e6a0c4e03bd74",
    "review unit separator sampling before changing the inventory pin");
  // The dense zip proof depends on the exact enumeration of 156 input
  // combinations and the result-descriptor checks of this helper.
  assert.equal(sha256(harness.get("iteratorZipUtils.js")),
    "225712bd535058c9e60000dbda45759be56b8e1e1d3999a531e44254ae46c94f",
    "review the joint iteration helper before changing the inventory pin");
  const entries = tree(dir, "test", pin.testSha256, (path, bytes, digest) => {
    if (basename(path).includes("_FIXTURE")) {
      auxiliary.set(path, { path, sha256: digest });
      return;
    }
    assert.ok(isUtf8(bytes), path);
    const row = metadata(bytes.toString("utf8"), path);
    for (const helper of row.harness) assert.ok(harness.has(helper), path + " needs " + helper);
    files.set(path, { ...row, sha256: digest });
  });
  function bytes(row) {
    const buf = readFileSync(join(dir, row.path));
    assert.equal(sha256(buf), row.sha256, "changed file " + row.path);
    return buf;
  }
  return { dir, helpers, fixtures: entries - files.size, files, harness, auxiliary, bytes, read(row) {
    const buf = bytes(row);
    assert.ok(isUtf8(buf), row.path);
    return buf.toString("utf8");
  } };
}
