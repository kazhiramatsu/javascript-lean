// Exercise the installed interface on the emitted bytes. The first call
// succeeds. Only the second call violates the nonzero requirement.
import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";

const source = "examples/npm/failing/calls.mjs";
const spec = "examples/npm/failing/calls.contract.json";
const temp = mkdtempSync(join(tmpdir(), "js-proof-diagnostic-"));
const dir = join(temp, "evidence");
const run = (args, status) => {
  const result = spawnSync("target/debug/js-proof", args, {encoding: "utf8", env: {...process.env, LANG: "ja_JP.UTF-8", LC_ALL: "ja_JP.UTF-8"}});
  assert.equal(result.error, undefined);
  assert.equal(result.status, status, result.stderr + result.stdout);
  return result;
};
try {
  for (const [name, value, expected] of [
    ["--budget", "513", "--budget must be in 0..=512"],
    ["--timeout-ms", "0", "--timeout-ms must be in 1..=300000"],
  ]) {
    const option = run(["verify", source, "--spec", spec, name, value, "--human"], 2);
    assert.ok(option.stderr.includes(expected), option.stderr);
    assert.ok(!option.stderr.includes("js-proof suite"));
  }
  const human = run(["artifact", "verify", source, spec, "--human", "--bundle", dir], 1);
  assert.equal(human.stdout, "");
  console.log(human.stderr);
  assert.ok(human.stderr.includes("divide(0n)"));
  assert.ok(human.stderr.includes(source + ":6:23"));
  assert.ok(human.stderr.includes(spec + ":9:"));
  assert.ok(human.stderr.includes("x !== 0n"));
  assert.ok(human.stderr.startsWith("error[call-precondition]  divide(0n) violates the argument contract"));
  assert.ok(human.stderr.includes("required by this precondition"));
  assert.ok(human.stderr.includes("Handle the case where x === 0n before calling divide."));
  assert.ok(!human.stderr.includes("LinkedReplay.lean"));
  const lines = human.stderr.split("\n");
  const code = lines.findIndex(s => s.includes("  return divide(1n) + divide(x);"));
  assert.ok(code > 0);
  assert.equal(lines[code + 1].indexOf("~"), lines[code].lastIndexOf("divide"));
  assert.equal(lines[code + 1].match(/~+/)?.[0], "~~~~~~~~~");

  const replay = run(["artifact", "replay", dir, "--source", source, spec, "--json"], 1);
  const checked = JSON.parse(replay.stdout);
  assert.equal(checked.status, "refuted");
  const [diagnostic] = checked.diagnostics;
  assert.equal(diagnostic.kind, "counterexample");
  assert.equal(diagnostic.primary.file, source);
  assert.equal(diagnostic.primary.column, 23);
  assert.equal(diagnostic.related.file, spec);
  assert.ok(diagnostic.message.includes("divide(0n)"));
  const range = (file, mark) => readFileSync(file).subarray(mark.offset, mark.endOffset).toString();
  assert.equal(range(source, diagnostic.primary), "divide(x)");
  assert.deepEqual(JSON.parse(range(spec, diagnostic.related)), ["ne", "$x", "0n"]);
  assert.deepEqual(diagnostic.stack, ["calls.mjs::total"]);

  const unknown = run(["artifact", "verify", source, spec, "--budget", "0", "--human"], 2);
  console.log(unknown.stderr);
  assert.ok(unknown.stderr.includes("budget-exhausted"));
  assert.ok(unknown.stderr.includes("No counterexample"));
  assert.ok(!unknown.stderr.includes("violates the argument contract"));

  // An incomplete single-file proof is still unknown. Its source site
  // comes from the same machine run, with no claim of a counterexample.
  const pending = run(["verify", source, "--spec", spec, "--json"], 2);
  const uncertain = JSON.parse(pending.stdout);
  assert.equal(uncertain.status, "unknown");
  const site = uncertain.diagnostics.find(d => d.code === "call-precondition");
  assert.equal(site.kind, "unknown");
  assert.equal(site.primary.column, 23);
  assert.equal(range(source, site.primary), "divide(x)");
  assert.equal(site.related.file, spec);
  assert.equal(site.label, "requires x !== 0n");
  assert.ok(site.help.includes("No counterexample was established"));
  assert.equal(uncertain.claims.find(c => c.name === "total").verdict, "unknown");

  // The first nested call and the second argument have both returned.
  // Only the still-active relay and helper lead to the failure.
  const nested = join(temp, "nested.mjs");
  const contract = join(temp, "nested.contract.json");
  const js = [
    "export function main(x){return relay(id(1n)) + relay(id(x));}",
    "function relay(x){return helper(x);}",
    "function id(x){return x;}",
    "function helper(x){return divide(x);}",
    "function divide(x){return 42n / x;}",
  ].join("\n");
  writeFileSync(nested, js);
  const rule = JSON.parse(readFileSync(spec, "utf8"));
  rule.module = "nested.mjs";
  rule.functions = ["main", "relay", "id", "helper"].map(name =>
    ({name, args:{x:"bigint"}, pre:true, post:{return:"$x"}})).concat(rule.functions[0]);
  writeFileSync(contract, JSON.stringify(rule));
  for (const [cmd, expectedCode] of [
    [["verify", nested, "--spec", contract], 2],
    [["artifact", "verify", nested, contract], 1],
  ]) {
    const output = run([...cmd, "--json"], expectedCode);
    const mark = JSON.parse(output.stdout).diagnostics.find(d => d.code === "call-precondition");
    assert.equal(mark.kind, expectedCode === 2 ? "unknown" : "counterexample");
    assert.equal(range(nested, mark.primary), "divide(x)");
    assert.deepEqual(mark.callers.map(c => range(nested, c.location)), ["relay(id(x))", "helper(x)"]);
    assert.equal(mark.callers[0].location.offset, js.indexOf("relay(id(x))"));
    assert.deepEqual(mark.callers.map(c => c.label), ["called from main", "called from relay"]);
    assert.equal(mark.callers[1].location.file, nested);
  }

  const wrong = join(temp, "wrong.contract.json");
  writeFileSync(wrong, readFileSync(spec, "utf8").replace('"calls.mjs"', '"earlier.mjs"'));
  const invalid = run(["artifact", "verify", source, wrong, "--json"], 2);
  const moduleIssue = JSON.parse(invalid.stdout).diagnostics[0];
  assert.equal(moduleIssue.code, "module-mismatch");
  assert.equal(moduleIssue.primary.file, wrong);
  assert.ok(moduleIssue.help.includes('"module" to "calls.mjs"'));
  assert.equal(range(wrong, moduleIssue.primary), '"earlier.mjs"');

  const fixed = join(temp, "calls.mjs");
  writeFileSync(fixed, readFileSync(source, "utf8").replace("+ divide(x)", "+ (x && divide(x))"));
  const corrected = run(["artifact", "verify", fixed, spec, "--json"], 0);
  assert.equal(JSON.parse(corrected.stdout).allProved, true);

  const linked = "examples/esm/contracts/";
  const missing = run(["linked", "verify", linked+"entry.mjs", linked+"entry.spec.json", "--human"], 2);
  assert.ok(missing.stderr.includes("MODULE CONTRACT pair"));
  assert.ok(!missing.stderr.includes("inside the package"));
  const mapped = run(["linked", "verify", linked+"unsafe-batch.mjs", linked+"unsafe-batch.spec.json",
    linked+"math.mjs", linked+"math.spec.json", "--human"], 1);
  console.log(mapped.stderr);
  assert.ok(mapped.stderr.includes("quotients([0n])"));
  assert.ok(mapped.stderr.includes("Map an imported helper that handles 0n before calling quotient."));
  assert.ok(mapped.stderr.includes("array element [0] is 0n"));
  assert.ok(mapped.stderr.includes("unsafe-batch.mjs:4:10"));
  assert.ok(mapped.stderr.includes("math.spec.json:9:14"));
  assert.ok(mapped.stderr.includes("~".repeat("xs.map(quotient)".length)));

  const modules = ["batch", "entry", "math"].flatMap(f => [f+".mjs", f+".spec.json"]).map(name => {
    const file = join(temp, name);
    const code = readFileSync(linked + name, "utf8");
    writeFileSync(file, name === "entry.mjs" ? code.replace("x && divide(x)", "divide(x)") : code);
    return file;
  });
  const callback = run(["linked", "verify", ...modules, "--human"], 1);
  console.log(callback.stderr);
  assert.ok(callback.stderr.includes("entry.mjs:4:10"));
  assert.ok(callback.stderr.includes("batch.mjs:4:10"));
  assert.ok(callback.stderr.includes("called from quotients"));
  assert.ok(!callback.stderr.includes("Map an imported helper"));
  assert.ok(callback.stderr.includes("~".repeat("xs.map(guarded)".length)));
  assert.ok(callback.stderr.includes("calls  quotients → guarded → divide"));

  const changed = join(temp, "quote-renamed.mjs");
  writeFileSync(changed, readFileSync("examples/npm/emitted/quote-renamed.mjs", "utf8")
    .replace("return s - 4n", "return o - 4n"));
  const mismatch = run(["package", "verify", "examples/npm/quote", "--emitted", changed, "--human"], 2);
  console.log(mismatch.stderr);
  assert.ok(mismatch.stderr.includes("not proved[program-mismatch]"));
  assert.ok(mismatch.stderr.includes(changed + ":7:10"));
  assert.ok(mismatch.stderr.includes("examples/npm/quote/index.js:5:10"));
  assert.ok(mismatch.stderr.includes("source gross"));
  assert.ok(!mismatch.stderr.includes("LinkedReplay.lean"));

  const big = run(["verify", "examples/guarded.mjs", "--spec", "examples/guarded.spec.json", "--human"], 1);
  console.log(big.stderr);
  assert.ok(big.stderr.includes("eager(0n) does not meet its result contract"));
  assert.ok(big.stderr.includes("expected  return 0n"));
  assert.ok(big.stderr.includes("received  throw RangeError"));
  assert.ok(big.stderr.includes("examples/guarded.mjs:10:10"));

  // The division throws at zero before the return statement is reached.
  const bindingSource = join(temp, "binding.mjs");
  const bindingSpec = join(temp, "binding.contract.json");
  writeFileSync(bindingSource, "export function f(x){const quotient = 1n / x; return 42n;}\n");
  writeFileSync(bindingSpec, JSON.stringify({
    ...rule, module: "binding.mjs",
    functions: [{name: "f", args: {x: "bigint"}, pre: true, post: {return: "42n"}}],
  }));
  const bindingResult = run(["artifact", "verify", bindingSource, bindingSpec, "--json"], 1);
  const [binding] = JSON.parse(bindingResult.stdout).diagnostics;
  assert.equal(binding.code, "postcondition");
  assert.deepEqual(binding.inputs, ["0n"]);
  assert.deepEqual(binding.actual, {throw: "RangeError"});
  assert.equal(binding.returnedExpression, false);
  assert.equal(binding.label, "function with the failing result");
  assert.equal(range(bindingSource, binding.primary), "f");
  assert.deepEqual(JSON.parse(range(bindingSpec, binding.related)), {return: "42n"});

  const values = run(["values", "verify", "examples/values.mjs", "--spec", "examples/values.spec.json", "--human"], 1);
  console.log(values.stderr);
  for (const message of ['truthFallback("")', 'expected  return ""', 'received  return "missing"', 'signed(-0)', 'expected  return -0', 'received  return 0']) {
    assert.ok(values.stderr.includes(message), message);
  }
} finally {
  rmSync(temp, {recursive:true, force:true});
}
