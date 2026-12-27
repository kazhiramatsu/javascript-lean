import test from "node:test";
import assert from "node:assert/strict";
import { concatLimit, metadata, modes, noDiagnostic, pin, sha256 } from "./inventory.mjs";
import { coverage, history, queue } from "./coverage.mjs";
import { arrayInitializer, disagreements, observe, observeDisagreement, receipts, route, scanCandidates } from "./check.mjs";
import { realmInventory, compareRealmNames } from "./realm.mjs";
import { graph, outcomeGraph } from "./graph.mjs";
import { differences, explorer, sourcePages } from "./publish.mjs";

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

test("free names must exclude globals, inherited methods, helper bindings and callbacks", () => {
  const harness = new Map([
    ["assert.js", "function assert() {}"], ["sta.js", "function UserError() {}"],
    ["compareArray.js", "var another;"], ["propertyHelper.js", "var fromPropertyHelper;"],
    ["promiseHelper.js", "function checkSequence() {}"], ["asyncHelpers.js", "function asyncTest() {}"],
    ["doneprintHandle.js", "Object.defineProperty(this,'foo',{value:1})"],
  ]);
  const names = realmInventory(harness);
  for (const key of ["constructor", "toString", "assert", "print", "another", "report",
    "foo", "Object", "Array", "Symbol", "asyncTest", "Error", "UserError", "TypeError", "checkSequence", "fromPropertyHelper", "undefined", "__proto__"]) assert.ok(names.includes(key), key);
  assert.equal(compareRealmNames(harness, names.toReversed()), names.length);
  assert.throws(() => compareRealmNames(harness, names.slice(1)));
  assert.throws(() => compareRealmNames(harness, [...names, "newGlobal"]));
});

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
  route(row, "assign");
  route(row, "binding");
  route(file("", "includes: [compareArray.js]").row, "bindingCompare");
  assert.throws(() => route(row, "bindingCompare"));
  route(file("", "includes: [compareArray.js]").row, "assignCompare");
  assert.throws(() => route(row, "assignCompare"));
  assert.throws(() => route(prop, "assign"));
  for (const name of ["properties", "constants", "classProperties", "bindingProperties"]) {
    route(prop, name);
    assert.throws(() => route(row, name));
  }
  const ctor = file("", "includes: [isConstructor.js]").row;
  route(ctor, "constructors");
  assert.throws(() => route(ctor, "properties"));
  assert.throws(() => route(prop, "constructors"));
  for (const profile of ["names", "numerics", "strings", "regexp", "imports", "bindings", "classErrors", "scopes", "resourceErrors", "lexicalErrors", "control", "functions", "iterations", "unicodeSets", "blocks"]) {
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

test("a raw syntax test receives the original initial characters and no harness", () => {
  const c = file("0;", syntax + "\rflags: [raw]");
  c.source = "#!/local\n" + c.source;
  route(c.row, "rawErrors");
  assert.throws(() => route(c.row, "parse"));
  assert.throws(() => route({ ...c.row, flags: [] }, "rawErrors"));
  assert.throws(() => route({ ...c.row, modes: ["strict"] }, "rawErrors"));
  assert.throws(() => route({ ...c.row, harness: ["assert.js"] }, "rawErrors"));
  assert.throws(() => observe(c, new Map()));
  assert.equal(observe({ ...c, source: " " + c.source }, new Map()), 1);
});

test("each realm is fresh and a runtime SyntaxError cannot count as a parse error", () => {
  const helper = new Map([["assert.js", ""], ["sta.js", ""]]);
  assert.equal(observe(file("if ('seen' in globalThis) throw 0; globalThis.seen = 1;"), helper), 2);
  assert.equal(observe(file("0 && 1 ?? 2;", syntax), helper), 2);
  assert.throws(() => observe(file("throw new SyntaxError();", syntax), helper));
  assert.throws(() => observe(file("with ({}) {}"), helper));
});

test("private-name factories use two fresh globals and the method realm's TypeError", () => {
  const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
  const item = file(`
    const first = $262.createRealm().global;
    const second = $262.createRealm().global;
    if ("$262" in first || "$262" in second) throw Error("host leaked");
    const source = "(class { #x = 3; read(obj) { return obj.#x; } })";
    const a = new (first.eval(source))();
    const b = new (second.eval(source))();
    if (a.read(a) !== 3 || b.read(b) !== 3) throw Error("missing field");
    let seen = false;
    try { a.read(b); } catch (e) {
      seen = e.constructor === first.TypeError && !(e instanceof TypeError);
    }
    if (!seen) throw Error("wrong origin");
  `, "features: [class, cross-realm]");
  item.profile = "classFactoryRealm";
  assert.equal(observe(item, helpers), 2);
  assert.throws(() => observe({ ...item, source: item.source.replace("=== first.", "=== second.") }, helpers));
  assert.throws(() => observe({ ...item, source: "$262.createRealm()" }, helpers));
  assert.throws(() => observe({ ...item, source: item.source + "$262.createRealm();" }, helpers));
  assert.throws(() => observe({ ...item, profile: "classFactory" }, helpers));
  assert.throws(() => route(item.row, "classFactory"));
  assert.throws(() => route(row, "classFactoryRealm"));
  assert.equal(observe(file('if ("$262" in globalThis) throw Error();'), helpers), 2);
});

test("runtime exceptions require a parsed Script and the specified constructor in that realm", () => {
  const helper = new Map([["assert.js", ""], ["sta.js", ""]]);
  const meta = "negative:\r  phase: runtime\r  type: SyntaxError";
  const script = file("throw new SyntaxError();", meta);
  route(script.row, "runtime");
  assert.equal(observe(script, helper), 2);
  assert.equal(observe(file("throw new SyntaxError();", meta + "\rflags: [raw]"), new Map()), 1);
  for (const code of ["let ; =", "0;", "throw new TypeError();", 'throw {name: "SyntaxError"};',
    "throw {constructor: SyntaxError};", "throw 5;"]) {
    assert.throws(() => observe(file(code, meta), helper));
  }
  for (const flags of ["module", "async", "CanBlockIsFalse"]) {
    assert.throws(() => route(file("", meta + "\rflags: [" + flags + "]").row, "runtime"));
  }
  assert.throws(() => route(file("", meta.replace("SyntaxError", "NotAllowed")).row, "runtime"));
  assert.throws(() => route(file("", meta.replace("SyntaxError", "Test262Error") + "\rflags: [raw]").row, "runtime"));
  assert.throws(() => route({ ...script.row, modes: ["strict"] }, "runtime"));
});

test("normal completion of a known runtime disagreement also has a checked effect", () => {
  const meta = "flags: [onlyStrict]\rnegative:\r  phase: runtime\r  type: ReferenceError";
  const record = file("this.undeclared = 5;", meta);
  const helper = new Map([["assert.js", ""], ["sta.js", ""]]);
  assert.equal(observeDisagreement(record, helper), 1);
  assert.throws(() => observe(record, helper));
  for (const body of ["5;", "this.undeclared = 0; 5;", "throw new ReferenceError();", "missing;"]) {
    assert.throws(() => observeDisagreement(file(body, meta), helper));
  }
  const inventory = { ...corpus, files: new Map([[path, record.row]]) };
  const separate = { ...proof, profile: "runtime", modes: ["strict"], sha256: record.row.sha256 };
  const result = coverage(inventory, [], [separate]);
  assert.equal(result.summary.totals.proved, 0);
  assert.equal(result.summary.divergences.variants, 1);
  assert.equal(result.rows[0].status, "pending");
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
  const group = { profile: "imports", phase: "parse", expected: "SyntaxError", observed: "accepted", files: [path] };
  const manifest = { revision: pin.revision, node: process.version, groups: [group] };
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
  assert.throws(() => disagreements(inventory, [], { ...manifest, groups: [group,group] }));
  assert.throws(() => disagreements(inventory, [], { ...manifest, revision: "other" }));
  assert.throws(() => disagreements(inventory, [], { ...manifest, node: "other" }));
  assert.throws(() => observeDisagreement({ ...file("import();", syntax), profile: "imports" }));
  assert.throws(() => observeDisagreement(file()));
});

test("the concat discrepancy needs the exact assertion failure in both realms", () => {
  const message = "[].concat(spreadableHasPoisonedIndex) throws a Test262Error exception Expected a Test262Error to be thrown but no exception was thrown at all";
  const body = "throw new Test262Error(" + JSON.stringify(message) + ");";
  const c = file(body);
  const item = { ...c, row: { ...c.row, path: concatLimit }, profile: "arrayConcat" };
  const harness = new Map([["sta.js", "function Test262Error(m) { this.message = m; }"], ["assert.js", ""]]);
  assert.equal(observeDisagreement(item, harness), 2);
  for (const source of ["", "throw new Test262Error();", body.replace("Test262Error(", "Error("),
    "if ((function() { return this; })()) " + body, "let = ;"]) {
    assert.throws(() => observeDisagreement({ ...item, source }, harness));
  }
  assert.throws(() => observeDisagreement({ ...item, row: { ...item.row, path } }, harness));
  const inventory = { ...corpus, files: new Map([[concatLimit, item.row]]), read: () => c.source };
  const group = { profile: item.profile, phase: "positive", expected: null, observed: "Test262Error",
    message, files: [concatLimit] };
  const manifest = { revision: pin.revision, node: process.version, groups: [group] };
  assert.deepEqual(disagreements(inventory, [], manifest), [item]);
  assert.throws(() => disagreements(inventory, [item], manifest));
  assert.throws(() => disagreements(inventory, [], { ...manifest, groups: [{ ...group, message: "" }] }));
  const entry = { ...proof, path: concatLimit, sha256: c.row.sha256, profile: item.profile };
  const { summary, rows } = coverage(inventory, [], [entry]);
  assert.equal(summary.kernel.phases.positive.files, 1);
  assert.equal(summary.totals.proved, 0);
  assert.deepEqual(summary.divergences, { files: 1, variants: 2 });
  assert.match(differences(summary, rows), /arg-length-near-integer-limit\.js/);
});

test("an escaped class field can fail parsing despite a proof of normal completion", () => {
  const c = file("class C { g\\u0065t\nx; }", "includes: [compareArray.js]\rflags: [generated]");
  const name = "test/language/statements/class/elements/escaped-get-field-asi-before-field.js";
  const item = { ...c, row: { ...c.row, path: name }, profile: "classElements" };
  assert.equal(observeDisagreement(item), 2);
  // A repaired spelling and an unrelated parse failure must both invalidate the observation.
  assert.throws(() => observeDisagreement({ ...item, source: "class C { g\\u0065t; x; }" }));
  assert.throws(() => observeDisagreement({ ...item, source: "class C { ? }" }));
  assert.throws(() => observeDisagreement({ ...item, row: { ...item.row, path } }));
  const inventory = { ...corpus, files: new Map([[name,item.row]]) };
  const entry = { ...proof, path: name, sha256: c.row.sha256, profile: item.profile };
  const { summary } = coverage(inventory, [], [entry]);
  assert.equal(summary.kernel.phases.positive.files, 1);
  assert.deepEqual(summary.divergences, { files: 1, variants: 2 });
  assert.equal(summary.totals.proved, 0);
  assert.throws(() => coverage(inventory, [], [{ ...entry, profile: "imports" }]));
});

test("mode-sensitive assignment certificates require the complete flag-derived mode list", () => {
  const { row } = file("var x; [x]=[1];");
  route(row, "write");
  assert.throws(() => route({ ...row, modes: [] }, "write"));
  assert.throws(() => route({ ...row, modes: ["sloppy"] }, "write"));
  assert.throws(() => route({ ...row, modes: ["strict","sloppy"] }, "write"));
  assert.throws(() => route({ ...row, flags: ["noStrict"] }, "write"));
  assert.throws(() => route(row, "writeProperties"));
  assert.throws(() => route(row, "writeCompareProperties"));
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

test("a proof without a diagnostic has its own pending group and cannot be credited", () => {
  const path = noDiagnostic[0], c = file("throw 0;", syntax);
  c.row.path = path;
  c.profile = "resourceErrors";
  const inventory = { files: new Map([[path, c.row]]) };
  const proof = { path, profile: c.profile, modes: c.row.modes, sha256: c.row.sha256 };
  route(c.row, c.profile);
  assert.throws(() => observe(c, new Map()), { message: path });
  assert.throws(() => observeDisagreement(c), { message: path });
  const result = coverage(inventory, [], [], [proof]);
  assert.deepEqual(result.summary.unobserved, { files: 1, variants: 2 });
  assert.equal(result.summary.totals.proved, 0);
  assert.equal(result.summary.pending["No engine result"], 1);
  assert.equal(result.summary.kernel.files, 1);
  assert.deepEqual(result.summary.kernel.phases.parse, { files: 1, variants: 2 });
  assert.equal(result.summary.divergences.files, 0);
  assert.throws(() => coverage(inventory, [proof]));
  assert.throws(() => coverage(inventory, [], [proof]));
  assert.throws(() => coverage(inventory, [], [], [{ ...proof, profile: "parse" }]));
  assert.throws(() => coverage(inventory, [], [], [proof, proof]));
});

test("the outcome graph shows each denominator and leaves disagreements in pending", () => {
  const phases = {
    positive: { files: 5, proved: 0, remaining: 5 },
    parse: { files: 4, proved: 4, remaining: 0 },
    resolution: { files: 3, proved: 2, remaining: 1 },
    runtime: { files: 2, proved: 1, remaining: 1 },
  };
  const kernel = { phases: { positive: { files: 1 }, parse: { files: 4 }, resolution: { files: 3 }, runtime: { files: 1 } } };
  const svg = outcomeGraph({ phases, kernel, revision: pin.revision },
    [{ status: "pending", phase: "resolution", reason: "Engine disagreement" },
     { status: "pending", phase: "positive", reason: "No engine result" }]);
  assert.throws(() => outcomeGraph({ phases, kernel, revision: pin.revision }, []));
  assert.match(svg, /class="blue" x="184" [^>]*width="35\.40"/);
  assert.match(svg, /0 held for engine disagreement and 1 without an engine result/);
  assert.match(svg, /Resolution error covers 2 of 3 files with 1 held/);
  assert.match(svg, /Runtime exception covers 1 of 2 files with 0 held/);
  for (const rate of ["0.0000%", "100.0000%", "66.6667%", "50.0000%"]) assert.ok(svg.includes(">" + rate + "<"));
  assert.ok(svg.includes('width="118.00"'));
  const result = explorer("<!--graph--><!--outcomes-->", "history", [], pin.revision, svg);
  assert.equal(result, "history" + svg);
});

test("file metadata cannot inject HTML into the offline report", () => {
  const out = explorer("<!--inventory-->", "", [{ ...row, features: ["</script>$&"] }], pin.revision);
  assert.ok(!out.includes("<"));
  assert.equal(JSON.parse(out).files[0].features[0], "</script>$&");
});

test("candidate scans keep records intact across input and byte limits", () => {
  const sources = Array.from({ length: 2051 }, (_, i) =>
    JSON.stringify([String(i), "positive", "", i === 2049 ? "あ".repeat(700000) : ""]));
  const commands = [];
  const hits = scanCandidates(sources, (id, args, input) => {
    assert.deepEqual(args, ["--run", "test262/Suggest.lean"]);
    const batch = input.trimEnd().split("\n");
    commands.push([id, batch.length]);
    return batch.map(line => JSON.stringify(["positive", JSON.parse(line)[0]])).join("\n") + "\n";
  });
  assert.deepEqual(commands, [["candidates-0", 2048], ["candidates-2048", 2], ["candidates-2050", 1]]);
  assert.deepEqual(hits.map(([, p]) => p), sources.map(line => JSON.parse(line)[0]));
  assert.deepEqual(scanCandidates([], () => assert.fail()), []);
  assert.deepEqual(scanCandidates(sources.slice(0, 3), () => ""), []);
  assert.throws(() => scanCandidates(sources, () => '["positive","2048"]'));
  assert.throws(() => scanCandidates([sources[0]], () => '["positive","0"]\n["positive","0"]'));
  assert.throws(() => scanCandidates([sources[0], sources[0]], () => ""));
  assert.throws(() => scanCandidates([sources[0]], () => '["positive","0","extra"]'));
});

test("the computed-script filter reads only an unambiguous opening array declaration", () => {
  const trivia = "/* meta */\r\n // note\n".repeat(128);
  for (const body of ["var t = [];", "var $0 = [ [1] ];", "var _name\n = [0, 1];"]) {
    assert.ok(arrayInitializer(trivia + body));
  }
  for (const body of ["/* var t = [];", "// var t = [];", "var t = { [1]: 2 };",
    "var t; var other = [];", "var t = class { [0]() {} };", "let x = 'var t = [';"]) {
    assert.ok(!arrayInitializer(trivia + body));
  }
});
