import test from "node:test";
import assert from "node:assert/strict";
import { metadata, modes, pin, sha256 } from "./inventory.mjs";
import { coverage, history, queue } from "./coverage.mjs";
import { disagreements, observe, observeDisagreement, receipts, route } from "./check.mjs";
import { graph } from "./graph.mjs";
import { explorer, sourcePages } from "./publish.mjs";

const path = "test/language/expressions/a.js";
function file(body = "assert(true);", yaml = "") {
  const source = "/*---\rdescription: test\r" + yaml + "\r---*/\r" + body;
  const row = { ...metadata(source, path), sha256: sha256(source) };
  return { row, source, profile: row.phase };
}
const { row, source } = file();
const corpus = { files: new Map([[path, row]]), helpers: 2, fixtures: 0 };
const proof = { path, profile: row.phase, sha256: row.sha256, modes: row.modes };
const syntax = "negative:\r  phase: parse\r  type: SyntaxError";

test("every required mode including raw modules", () => {
  assert.deepEqual(modes([]), ["sloppy", "strict"]);
  assert.deepEqual(modes(["generated", "noStrict"]), ["sloppy"]);
  assert.deepEqual(modes(["onlyStrict", "async"]), ["strict"]);
  assert.deepEqual(modes(["raw"]), ["raw"]);
  assert.deepEqual(modes(["module", "raw"]), ["module"]);
  assert.deepEqual(modes(["module"]), ["module"]);
  assert.throws(() => modes(["onlyStrict", "noStrict"]));
  assert.throws(() => modes(["CanBlockIsTrue", "CanBlockIsFalse"]));
  assert.throws(() => modes(["mystery"]));
});

test("bare CR frontmatter and harness order leave the source intact", () => {
  const spec = file("", "flags: [async]\rincludes: [compareArray.js]");
  assert.deepEqual(spec.row.harness, ["assert.js","sta.js","doneprintHandle.js","compareArray.js"]);
  assert.deepEqual(file("", "flags: [module, raw]").row.harness, []);
  assert.ok(source.includes("\r"));
  assert.equal(queue(spec.row), "Async completion");
  assert.throws(() => metadata("assert(true);", path));
  assert.throws(() => file("", "negative: {phase: compile, type: SyntaxError}"));
});

test("unmodeled metadata cannot enter a proof", () => {
  route(row, "positive");
  route(file("", syntax).row, "parse");
  route(file("", syntax).row, "assignment");
  assert.throws(() => route(row, "assignment"));
  assert.throws(() => route(row, "unrecognized"));
  for (const key of ["flags: [module]", "flags: [async]", "flags: [raw]",
    "includes: [propertyHelper.js]", "flags: [CanBlockIsFalse]"]) {
    assert.throws(() => route(file("", key).row, "positive"));
  }
  assert.throws(() => route(row, "parse"));
  assert.throws(() => route(file("", syntax.replace("SyntaxError", "TypeError")).row, "parse"));
  assert.throws(() => route(file("", syntax.replace("parse", "runtime")).row, "parse"));
});

test("only the declared profile can use its exact ordered helper list", () => {
  const prop = file("", "includes: [propertyHelper.js]").row;
  route(row, "classes");
  for (const name of ["properties", "constants", "classProperties"]) {
    route(prop, name);
    assert.throws(() => route(row, name));
  }
  const ctor = file("", "includes: [isConstructor.js]").row;
  route(ctor, "constructors");
  assert.throws(() => route(ctor, "properties"));
  assert.throws(() => route(prop, "constructors"));
  for (const profile of ["names", "numerics", "strings", "regexp", "imports", "bindings"]) {
    route(file("", syntax).row, profile);
    assert.throws(() => route(prop, profile));
    assert.throws(() => route(file("", syntax + "\rincludes: [propertyHelper.js]").row, profile));
  }
  for (const modified of [row, { ...prop, harness: prop.harness.toReversed() },
    { ...prop, includes: ["compareArray.js"] }, { ...prop, modes: ["module"] },
    file("", "includes: [propertyHelper.js, compareArray.js]").row]) {
    assert.throws(() => route(modified, "properties"));
  }
});

test("each realm is fresh and a runtime SyntaxError cannot count as a parse error", () => {
  const helper = new Map([["assert.js", ""], ["sta.js", ""]]);
  assert.equal(observe(file("if ('seen' in globalThis) throw 0; globalThis.seen = 1;"), helper), 2);
  assert.equal(observe(file("0 && 1 ?? 2;", syntax), helper), 2);
  assert.throws(() => observe(file("throw new SyntaxError();", syntax), helper));
  assert.throws(() => observe(file("with ({}) {}"), helper));
});

test("only exact Lean responses and source echoes pass the gate", () => {
  const accept = lines => receipts([file()], [["Case0.proved"]], lines);
  const ok = "'Case0.proved' depends on axioms: [propext]";
  const echo = "source " + JSON.stringify(source);
  assert.equal(accept([ok, echo]).length, 1);
  for (const lines of [[ok], [ok, echo, echo], [ok, echo.replace("true", "false")],
    [ok.replace("Case0", "Case1"), echo], [ok.replace("propext", "sorryAx"), echo],
    [ok.replace("propext", "Classical.choice"), echo]]) {
    assert.throws(() => accept(lines));
  }
});

test("missing, duplicated and stale evidence cannot inflate coverage", () => {
  const count = proofs => coverage(corpus, proofs).summary.totals;
  assert.equal(count([]).proved, 0);
  assert.equal(count([]).remaining, 1);
  assert.deepEqual(count([proof]), { files: 1, proved: 1, remaining: 0, variants: 2, provedVariants: 2 });
  assert.throws(() => count([proof, proof]));
  assert.throws(() => count([{ ...proof, sha256: "stale" }]));
  assert.throws(() => count([{ ...proof, modes: ["sloppy"] }]));
  assert.throws(() => count([{ ...proof, path: "other.js" }]));
});

test("separate parser discrepancies can neither earn coverage nor hide a change", () => {
  // The source would throw if executed. Its predicted parse failure is
  // intentionally wrong for this synthetic ledger entry.
  const c = file("throw 0;", syntax);
  const inventory = { ...corpus, files: new Map([[path,c.row]]), read: () => c.source };
  const item = { ...proof, sha256: c.row.sha256, profile: "imports" };
  const manifest = { revision: pin.revision, node: process.version, profile: "imports",
    phase: "parse", expected: "SyntaxError", observed: "accepted", files: [path] };
  const [testCase] = disagreements(inventory, [], manifest);
  assert.equal(observeDisagreement(testCase), 2);
  const result = coverage(inventory, [], [item]);
  assert.deepEqual(result.summary.divergences, { files: 1, variants: 2 });
  assert.equal(result.summary.totals.proved, 0);
  assert.equal(result.summary.totals.remaining, 1);
  assert.equal(result.summary.pending["Engine disagreement"], 1);
  assert.equal(result.rows[0].status, "pending");
  assert.throws(() => coverage(inventory, [item], [item]));
  assert.throws(() => coverage(inventory, [], [item,item]));
  assert.throws(() => coverage(inventory, [], [{ ...item, modes: ["strict"] }]));
  assert.throws(() => coverage(inventory, [], [{ ...item, sha256: "other" }]));
  assert.throws(() => disagreements(inventory, [c], manifest));
  assert.throws(() => disagreements(inventory, [], { ...manifest, files: [path,path] }));
  assert.throws(() => disagreements(inventory, [], { ...manifest, revision: "other" }));
  assert.throws(() => disagreements(inventory, [], { ...manifest, node: "other" }));
  assert.throws(() => observeDisagreement(file("import();", syntax)));
  assert.throws(() => observeDisagreement(file()));
});

test("milestones are reproducible and a new pin cannot change the denominator in place", () => {
  const { summary } = coverage(corpus, [proof]);
  const h = { revision: pin.revision, files: 1, variants: 2, points: [] };
  const base = history(h, coverage(corpus, []).summary, "Before Test262");
  assert.throws(() => history(base, summary));
  assert.throws(() => history(base, summary, "Invalid,name"), /invalid milestone/);
  const current = history(base, summary, "Sample");
  assert.deepEqual(history(current, summary), current);
  assert.throws(() => history({ ...current, revision: "changed" }, summary));
  assert.throws(() => history({ ...current, files: 2 }, summary));
  assert.match(graph(summary, current), /1 \/ 1/);
  assert.match(graph(summary, current), /100\.0000%/);
});

test("source lists partition the exact proof set into bounded pages", () => {
  const rows = Array.from({ length: 402 }, (_, i) => ({
    ...row, status: "proved", reason: i ? "positive" : "names", path: "test/a(x)/" + i + ".js",
  }));
  const summary = { revision: pin.revision, totals: { proved: 402, provedVariants: 804 } };
  const pages = sourcePages(summary, rows);
  assert.deepEqual(pages.map(p => p.count), [1, 400, 1]);
  assert.equal(new Set(pages.map(p => p.file)).size, 3);
  assert.match(pages[0].body, /a%28x%29\/0\.js/);
  assert.throws(() => sourcePages(summary, rows.slice(1)));
  assert.throws(() => sourcePages(summary, [{ ...rows[0], reason: "../unsafe" }, ...rows.slice(1)]));
});

test("file metadata cannot inject HTML into the offline report", () => {
  const out = explorer("<!--inventory-->", "", [{ ...row, features: ["</script>$&"] }], pin.revision);
  assert.ok(!out.includes("<"));
  assert.equal(JSON.parse(out).files[0].features[0], "</script>$&");
});
