import test from "node:test";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import assert from "node:assert/strict";
import { linePlan } from "./regexp-line.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";
import { localeListSample } from "./intl-case-list.mjs";
import { collatorResolutionPath } from "./intl-collator-keys.mjs";
import { localeMinimizePath } from "./intl-locale-likely.mjs";
import { casePlanePath } from "./string-case-plane.mjs";
import { evalFlagPlan } from "./regexp-eval-flags.mjs";
import { emojiProfile } from "./emoji-sets.mjs";
import { fallbackRealm, intlFallbackMetadata } from "./intl-fallback.mjs";
import { repeatedMonth, validateRepeatedMonth } from "./temporal-repeated-month.mjs";
import { validateZoneConflict, zoneConflict, zoneConflictFiles } from "./temporal-zone-conflict.mjs";
import { timeConflict, validateTimeConflict } from "./temporal-time-designator.mjs";
import { isoFailure, isoFiles } from "./temporal-iso-resolution.mjs";
import { derivedFailure, derivedFiles } from "./function-class-throw.mjs";
import { emptyEraFailure, emptyEraFiles } from "./temporal-era-validation.mjs";
import { fallbackFailure, fallbackFiles } from "./temporal-calendar-fallback.mjs";
import { wideDuration, wideFailure } from "./temporal-duration-limit.mjs";
import { temporalMetadata, observeTemporal } from "./temporal.mjs";
import { cyclePath, cycleProfile, cycleTargets } from "./import-cycle.mjs";
import { concatLimit, metadata, modes, noDiagnostic, pin, sha256 } from "./inventory.mjs";
import { coverage, history, queue } from "./coverage.mjs";
import { arrayInitializer, disagreements, observe, observeDisagreement, ordinaryScript, receipts, route, scanCandidates } from "./check.mjs";
import { Script } from "node:vm";
import { relativePhrasesDelta } from "./intl-relative-phrases.mjs";
import { unobservedDiagnosticModes, observeDiagnosticSelection } from "./diagnostics.mjs";
import findings from "./diagnostics.json" with { type: "json" };
import { realmInventory, compareRealmNames, intrinsicInventory, compareIntrinsicNames, scriptContext, detachHost, foreignArrayHost } from "./realm.mjs";
import { proxyWithDiagnostics, proxyWithProfile } from "./proxy-with.mjs";
import { disposeDifference, disposeFailure } from "./async-dispose.mjs";
import { evalDifferences, evalMissingThrow } from "./eval-arguments.mjs";
import { evalSpreadPath, validateEvalSpread } from "./call-eval-spread.mjs";
import { regionPaths, regionProfile, validateRegionArgs } from "./species-region.mjs";
import { tailPositionPaths, validateTailPosition } from "./tail-position.mjs";
import { callTailPaths, validateCallTail } from "./call-tail.mjs";
import { tailPaths, templateTailProfile, validateTemplateTail, stageTailHelper } from "./template-tail.mjs";
import { superSequencePath, superSequenceDigest, validateSuperSequence, superSequenceMessage, observeSuperSequence } from "./sm-super-sequence.mjs";
import { superOrderPath, smSuperOrder, validateSuperOrder, superOrderMessage, observeSuperOrder } from "./sm-super-order.mjs";
import { datePaths, legacyDatePaths, validateDate, checkDateTrace } from "./date-reentry.mjs";
import { reentryPaths, reentryMessage, validateReentry, checkReentryTrace } from "./iterator-reentry.mjs";
import { arrayPrintHost, arrayPrintPath } from "./array-print.mjs";
import { throwTypeDiagnostics, throwTypeProfile } from "./throw-type.mjs";
import { typedIntegrityMetadata, typedIntegrityPlan } from "./typed-integrity.mjs";
import { compileProfile, constructorScript } from "./constructor-scripts.mjs";
import { graph, outcomeGraph } from "./graph.mjs";
import { differences, explorer, historyTable, moduleTable, sourcePages } from "./publish.mjs";

for (const [profile,file,digest] of [
  ["regExpLineTable","7.8.5-01.js","27405204de9ff6ee731c75ffffc913d2c7c9641bf1a5c99dde4a11b97425ff43"],
  ["regExpRangeEval","unicode-class-range.js","2fd91c0d87da6fe41f7157f2380dc412efc3caced8120d26630d6842c788f4bf"],
]) test(`${profile} cannot run with a changed host or script`, () => {
  const row = {path:"test/staging/sm/RegExp/"+file,sha256:digest,
    features:[],flags:[],includes:[],harness:["assert.js","sta.js"],
    modes:["sloppy","strict"],phase:"positive",type:null};
  route(row,profile);
  const fake = new Map([["assert.js",""],["sta.js",""]]);
  assert.throws(()=>linePlan(row,profile,"",fake),{name:"AssertionError"});
  assert.throws(()=>linePlan({...row,sha256:sha256("")},profile,"",fake),{name:"AssertionError"});
  assert.throws(()=>linePlan({...row,harness:[]},profile,"",fake),{name:"AssertionError"});
  assert.throws(()=>route({...row,features:["Reflect"]},profile));
});

for (const [profile,file,digest] of [
  ["regExpEvalInvalid","A5_T3","27aa5356ec57605be4c1aca45a089f83f9527dfc9f3a01fbe59df684dc7b369e"],
  ["regExpEvalMath","A8_T11","c58da73ed4e9a237b19ddf8e0de9cf462e2128ad83fed642317bda14d5502d71"],
]) test(profile+" requires the complete source, matching profile and original helpers",()=>{
  const row = {path:"test/built-ins/RegExp/S15.10.4.1_"+file+".js",sha256:digest,
    features:[],flags:[],includes:[],harness:["assert.js","sta.js"],
    modes:["sloppy","strict"],phase:"positive",type:null};
  route(row,profile);
  const fake = new Map([["assert.js",""],["sta.js",""]]);
  for (const change of [{},{sha256:sha256("")},{harness:[]},{modes:["sloppy"]},{features:["Reflect"]}])
    assert.throws(()=>evalFlagPlan({...row,...change},profile,"",fake),{name:"AssertionError"});
  assert.throws(()=>route({...row,flags:["noStrict"]},profile));
});

test("raw Unicode matching requires its exact source and comparison harness", () => {
  const profile = "regExpRawUnits", path = "test/staging/sm/RegExp/unicode-raw.js";
  const row = {path,sha256:"711c1413713492c40ae099f23ce855b585c2e32100f00b1a60790360565a13e8",
    features:[],flags:[],includes:["compareArray.js"],harness:["assert.js","sta.js","compareArray.js"],
    modes:["sloppy","strict"],phase:"positive",type:null};
  route(row,profile);
  const fake = new Map(row.harness.map(name=>[name,""]));
  for (const changes of [{},{sha256:sha256("")},{modes:["strict"]},{includes:[]},
    {path:path.replace("-raw","-class-raw")},{harness:["assert.js","sta.js"]}])
    assert.throws(()=>linePlan({...row,...changes},profile,"",fake),{name:"AssertionError"});
  assert.throws(()=>route({...row,features:["RegExp.escape"]},profile));
});

test("property probes pin the key, features, modes and ordered helpers", () => {
  const profile = "harnessProbe", path = "test/harness/propertyhelper-verifyenumerable-not-enumerable-symbol.js";
  const row = {path,sha256:"5c503fbc3e68237c1b5f6a3f3134f7c86d21c0e21dcd90c5e87586f8398b6992",
    features:["Symbol"],flags:[],includes:["propertyHelper.js"],
    harness:["assert.js","sta.js","propertyHelper.js"],modes:["sloppy","strict"],phase:"positive",type:null};
  route(row,profile);
  for (const change of [{sha256:""},{modes:["strict"]},{features:[]},{flags:["noStrict"]},
    {harness:["assert.js","sta.js"]},{includes:[]},{path:path.replace("-symbol","")}])
    assert.throws(()=>route({...row,...change},profile));
  assert.throws(()=>observe({row,source:"verifyEnumerable({}, 'a');",profile},new Map()));
});

test("array assertion clients require compareArray.js and the exact feature set", () => {
  const profile = "harnessArray", path = "test/harness/compare-array-message.js";
  const row = {path,sha256:"d1a4ca5cd9c76420131acbeff537af6680295a30fa1294e85db259143b5d0f47",
    features:["BigInt","Symbol"],flags:[],includes:["compareArray.js"],
    harness:["assert.js","sta.js","compareArray.js"],modes:["sloppy","strict"],phase:"positive",type:null};
  route(row,profile);
  for (const change of [{sha256:""},{modes:["strict"]},{features:["Symbol"]},
    {harness:["assert.js","sta.js"]},{includes:[]},{path:"test/harness/compare-array-symbol.js"}])
    assert.throws(()=>route({...row,...change},profile));
  assert.throws(()=>observe({row,source:"assert.compareArray([],[]);",profile},new Map()));
});

test("structural self-tests bind the specific helper, feature and source", () => {
  const profile = "harnessDeep", path = "test/harness/deepEqual-primitives-bigint.js";
  const row = {path,sha256:"a4b8440bb5b7b3cffac654d12b648684e3bbf48e86929602b8e8b435bcaff43f",
    features:["BigInt"],flags:[],includes:["deepEqual.js"],harness:["assert.js","sta.js","deepEqual.js"],
    modes:["sloppy","strict"],phase:"positive",type:null};
  route(row,profile);
  for (const change of [{sha256:""},{modes:["strict"]},{features:[]},{flags:["async"]},
    {harness:["sta.js","assert.js","deepEqual.js"]},{includes:["compareArray.js"]}])
    assert.throws(()=>route({...row,...change},profile));
  assert.throws(()=>observe({row,source:"assert.deepEqual(0,0);",profile},new Map()));
});

test("harness self-tests bind both helpers, the original and the required modes", () => {
  const profile = "harnessSelf", path = "test/harness/assert-notsamevalue-tostring.js";
  const row = {path,sha256:"f5da07853bf0f1f38858ad905a1d355d033c18985bb19af321626a24972aefa4",
    features:["async-functions"],flags:[],includes:[],harness:["assert.js","sta.js"],
    modes:["sloppy","strict"],phase:"positive",type:null};
  route(row,profile);
  for (const change of [{sha256:""},{modes:["strict"]},{features:[]},{flags:["async"]},
    {harness:["sta.js","assert.js"]},{includes:["compareArray.js"]},{path:"test/harness/sta.js"}])
    assert.throws(()=>route({...row,...change},profile));
  assert.throws(()=>requireAssertionHelpers(new Map([["assert.js",""],["sta.js",""]])),
    /unexpected assertion helper assert/);
  assert.throws(()=>observe({row,source:"assert(true);",profile},new Map()));
});

test("braced regexp eval requires the correct file and array harness", () => {
  const profile="regExpBraced";
  const files=[
    ["test/staging/sm/RegExp/unicode-braced.js","2b147b9784c0818c30aebf65af02898dd5adb330a87d0097deb09564a53e8d75"],
    ["test/staging/sm/RegExp/unicode-class-braced.js","5499704c0db7568909ce1d55e2d8f2d18b9e18fdf6f4d6eff7be271116d3a8c8"],
  ];
  for(const [path,digest] of files) {
    const row={path,sha256:digest,phase:"positive",type:null,flags:[],features:[],
      includes:["compareArray.js"],harness:["assert.js","sta.js","compareArray.js"],modes:["sloppy","strict"]};
    assert.equal(compileProfile(profile),true);
    route(row,profile);
    const source="new RegExp('a')";
    for(const change of [{path:files.find(([k])=>k!==path)[0]},{includes:[]},
        {sha256:sha256(source)},{harness:["assert.js","sta.js"]},{modes:["sloppy"]}]) {
      assert.throws(()=>route({...row,...change},profile));
      assert.throws(()=>constructorScript({...row,...change},profile,source));
    }
    assert.throws(()=>constructorScript(row,profile,source));
    assert.throws(()=>route(row,"stringBraced"));
  }
});

test("braced escape eval checks the complete source before parsing individual expressions", () => {
  const profile="stringBraced", path="test/staging/sm/String/unicode-braced.js";
  const source='eval("x.split()");';
  const row={path,sha256:"8c53e10a53448a4026e721b49cb35775c399f010e32d2a53b35deac116124722",
    phase:"positive",type:null,flags:[],features:[],includes:[],harness:["assert.js","sta.js"],modes:["sloppy","strict"]};
  assert.equal(compileProfile(profile),true);
  route(row,profile);
  for (const change of [{path:path+"x"},{sha256:sha256(source)},{flags:["noStrict"]},{features:["regexp"]},
    {harness:["assert.js"]},{modes:["strict"]}]) {
    assert.throws(()=>route({...row,...change},profile));
    assert.throws(()=>constructorScript({...row,...change},profile,source));
  }
  assert.throws(()=>constructorScript(row,profile,source));
  assert.equal(constructorScript(row,"stringPointBulk",source),false);
});

test("split eval checks the complete source before parsing individual expressions", () => {
  const profile="stringSplitEval", path="test/staging/sm/String/split-xregexp.js";
  const source='eval("x.split()");';
  const row={path,sha256:"ed619de2714425b88ce69a9fdab0d0dcb3b0e89e5d28d6411eb6058543215f56",
    phase:"positive",type:null,flags:[],features:[],includes:[],harness:["assert.js","sta.js"],modes:["sloppy","strict"]};
  assert.equal(compileProfile(profile),true);
  route(row,profile);
  for (const change of [{path:path+"x"},{sha256:sha256(source)},{flags:["noStrict"]},{features:["regexp"]},
    {harness:["assert.js"]},{modes:["strict"]}]) {
    assert.throws(()=>route({...row,...change},profile));
    assert.throws(()=>constructorScript({...row,...change},profile,source));
  }
  assert.throws(()=>constructorScript(row,profile,source));
  assert.equal(constructorScript(row,"stringPointBulk",source),false);
});

test("an HTML comment alone cannot authorize construction in an Annex B Script", () => {
  const profile = "annexDynamicComment";
  const path = "test/annexB/built-ins/Function/createdynfn-html-open-comment-body.js";
  const source = 'Function("<!--");';
  const row = {path,sha256:"def835fc7c068e6a0546bf0e84a83fe2758295dc45e77140aa551278f1bff38e"};
  assert.equal(compileProfile(profile),true);
  assert.throws(() => constructorScript(row,profile,source));
  assert.throws(() => constructorScript({...row,sha256:sha256(source)},profile,source));
  assert.throws(() => constructorScript({...row,path:path+"x"},profile,source));
});

test("a RegExp factory payload alone cannot enable string compilation", () => {
  const profile = "regExpInstanceStorage";
  const path = "test/staging/sm/RegExp/instance-property-storage-introspection.js";
  const changed = 'Function("return /(?:)/;")()';
  const row = {path,sha256:"526ebc379874ba84dd085fc24e4621ed3f866955f981df72e76b797260316b5c"};
  assert.equal(compileProfile(profile),true);
  assert.throws(()=>constructorScript(row,profile,changed));
  assert.throws(()=>constructorScript({...row,sha256:sha256(changed)},profile,changed));
  assert.throws(()=>constructorScript({...row,path:path+"x"},profile,changed));
});

test("a constructor in a descriptor test needs both the pinned path and original script", () => {
  const profile = "functionDescriptorDynamic";
  const path = "test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-187.js";
  const row = {path,sha256:"4460ef42b4eddcb4a64ca4c6d8a4ee5ecadbf45e50478c7bddd91cb3809b7e66"};
  const changed = "Function('return 7;')";
  assert.equal(compileProfile(profile),true);
  assert.equal(constructorScript(row,"functionDescriptor",changed),false);
  assert.throws(() => constructorScript(row,profile,changed));
  assert.throws(() => constructorScript({...row,sha256:sha256(changed)},profile,changed));
  assert.throws(() => constructorScript({...row,path:path+"x"},profile,changed));
});

test("resizable view checks pin the digest, mode, feature and subclass helper", () => {
  const path = "test/built-ins/Object/freeze/typedarray-backed-by-resizable-buffer.js";
  const profile = "typedFreeze", includes = ["resizableArrayBufferUtils.js"];
  const row = { path, sha256:"f14dd66d0ce75e72910f9c8b0539bea247bac283ed7c78f0109222c593fbf3e9",
    phase:"positive", type:null, modes:["sloppy","strict"], flags:[], features:["resizable-arraybuffer"],
    includes, harness:["assert.js","sta.js",...includes] };
  route(row,profile);
  for (const patch of [
    { path:path+"x" }, { sha256:sha256("") }, { features:[] }, { flags:["onlyStrict"] },
    { modes:["strict"] }, { includes:[] }, { harness:row.harness.slice(0,2) },
  ]) assert.throws(() => typedIntegrityMetadata({...row,...patch},profile));
  assert.throws(() => typedIntegrityMetadata(row,"typedDefineSeries"));
  assert.throws(() => typedIntegrityPlan(row,"void 0",new Map(),profile),{code:"ERR_ASSERTION"});
});

test("with resolves a var initializer against an object after reserving its global", () => {
  const ctx = scriptContext();
  new Script('var o = {foo: 42}; with (o) { var foo = "set in with"; }').runInContext(ctx);
  assert.deepEqual(Object.getOwnPropertyDescriptor(ctx, "foo"),
    { value: undefined, writable: true, enumerable: true, configurable: false });
  assert.deepEqual(Object.getOwnPropertyDescriptor(ctx.o, "foo"),
    { value: "set in with", writable: true, enumerable: true, configurable: true });
});

import { literalReplay } from "./long-literal.mjs";

test("long repeated literals bind all bytes and share only the payload", () => {
  const text = 'a"b'.repeat(400), a = "var line = ", b = ";\r\nif (line !== ", c = ") throw new Test262Error('bad');";
  const body = a+"'"+text+"'"+b+"'"+text+"'"+c;
  const saved = new Map();
  const code = literalReplay(readFileSync(new URL("./LongLiteral.lean",import.meta.url),"utf8"),
    "Case24",body,(name,s) => saved.set(name,s));
  const chunks = [...saved.values()].slice(3);
  assert.deepEqual([...saved.values()].slice(0,3),[a,b,c]);
  assert.equal(chunks.join(""),text);
  assert.deepEqual(chunks.map(s => s.length),[512,512,176]);
  assert.doesNotMatch(code,/LITERAL_|Test262Error|if \(line/);
  assert.match(code,/def payload := piece0 \+\+ \(piece1 \+\+ \(piece2\)\)/);
  assert.match(code,/BinaryScript\.LongLiteral\.append clean0 \(BinaryScript\.LongLiteral\.append clean1 \(clean2\)\)/);
  for (const source of [body.replace(text,"other"),body.replaceAll(text,"\\n"),
    body.replaceAll(text,"𝄞"),body.replaceAll(text,"\r"),body.replaceAll(text,""),"var x = 1;"]) {
    assert.throws(() => literalReplay("","Case1",source,() => {}));
  }
});

import { operatorGroups, operatorReplay } from "./operator-groups.mjs";

test("operator groups preserve comments, lookahead and every original byte", () => {
  const a = "\r\nif (false) {throw new Test262Error('a');} ";
  const b = "\n// tag\n// more\nassert.sameValue(2*4,8);\n";
  assert.deepEqual(operatorGroups(a+b,10),[a,b]);
  const source = (a+b).repeat(30);
  const saved = [];
  const code = operatorReplay("GROUP_DEFINITIONS\nGROUP_CHECKS\nGROUP_CHAIN\nGROUP_BODY","Case9",source,
    (name,s) => { assert.equal(name,"Case9.group"+saved.length); saved.push(s); });
  assert.ok(saved.length > 1);
  assert.equal(saved.join(""),source);
  assert.doesNotMatch(code,/GROUP_|Test262Error/);
  assert.match(code,/a0\.Verified false \(some a1.first\)/);
  assert.match(code,/Frame.join checked0/);
});

test("stateful operator programs check both parsers before evaluating one program", () => {
  const body = "function a() {return 1;}" + "\nassert.sameValue(a(),1);".repeat(120);
  const saved = [];
  const code = operatorReplay(readFileSync(new URL("./OperatorSequence.lean",import.meta.url),"utf8"),
    "Case42",body,(name,s) => { assert.equal(name,"Case42.group"+saved.length); saved.push(s); },true);
  assert.ok(saved.length > 1);
  assert.equal(saved.join(""),body);
  assert.doesNotMatch(code,/GROUP_|assert.sameValue/);
  assert.match(code,/a0\.Verified false \(some a1.first\) true/);
  assert.match(code,/Part.join checked0false checked0true/);
  assert.match(code,/a0\.program \+\+ \(a1\.program/);
  assert.match(code,/BinaryScript.check false program/);
  assert.match(code,/BinaryScript.check true program/);
});

import { theoremNames } from "./parts.mjs";

const path = "test/language/expressions/a.js";
function file(body = "assert(true);", yaml = "") {
  const source = "/*---\rdescription: test\r" + yaml + "\r---*/\r" + body;
  const row = { ...metadata(source, path), sha256: sha256(source) };
  return { row, source, profile: row.phase };
}
const { row, source } = file();
const corpus = { files: new Map([[path, row]]), helpers: 2, fixtures: 0 };
const proof = { path, profile: row.phase, sha256: row.sha256, modes: row.modes,
  audit: { "Case0.proved": [], "Case0.composed": ["propext"] } };
test("Temporal requires its own Script lane and the pinned helper in both modes", () => {
  for (const [profile,helper] of [["temporalProperty","propertyHelper.js"],["temporalConstructor","isConstructor.js"]]) {
    const testFile = file("assert(true);", "features: [Temporal]\rincludes: ["+helper+"]");
    const row = { ...testFile.row, path:"test/built-ins/Temporal/Instant/sample.js" };
    const item = { row, source:testFile.source, profile };
    route(row,profile);
    const inventory = { files:new Map([[row.path,row]]), helpers:3, fixtures:0 };
    const audit = Object.fromEntries(theoremNames(row, 0, "proofs", profile).map(k => [k, []]));
    const evidence = { path:row.path, sha256:row.sha256, modes:row.modes, profile, audit };
    assert.deepEqual(coverage(inventory,[evidence]).summary.temporal,
      { node:"v26.15.1", files:1, observations:2 });
    assert.throws(() => coverage(inventory,[{ ...evidence,profile:"properties" }]));
    assert.throws(() => route(testFile.row,profile));
    assert.throws(() => route(row,profile === "temporalConstructor" ? "constructors" : "properties"));
    assert.throws(() => observe(item,new Map()),/native runtime/);
    for (const change of [{phase:"runtime"},{type:"TypeError"},{flags:["module"]},{modes:["sloppy"]},
        {features:[]},{features:["Temporal","cross-realm"]},{includes:[]},{harness:[]}]) {
      assert.throws(() => temporalMetadata({ ...row, ...change },profile));
      assert.throws(() => route({ ...row, ...change },profile));
    }
  }
  assert.equal(observeTemporal([],new Map()),null);
});

test("async totals follow each proved execution's flags, including Modules", () => {
  const files = new Map(), proofs = [];
  for (const [profile,flags] of [["asyncSourceText",[]], ["plain",["async"]],
    ["sloppy",["async","noStrict"]], ["module",["module","async"]], ["pending",["async"]]]) {
    const path = "test/language/" + profile + ".js";
    const item = { ...row, path, flags, modes: modes(flags) };
    files.set(path,item);
    if (profile === "pending") continue;
    const audit = Object.fromEntries(theoremNames(item, proofs.length, "proofs", profile).map(k => [k, []]));
    proofs.push({ ...proof, path, profile, modes: item.modes, audit });
  }
  const { summary } = coverage({ ...corpus, files },proofs);
  assert.equal(summary.composition.profiles.asyncSourceText.files, 1);
  assert.deepEqual(summary.asyncVariants,{ scripts: 3, modules: 1 });
  assert.equal(summary.totals.provedVariants,6);
});

test("module outcomes partition roots without granting credit for an unchecked file", () => {
  const flags = ["module"], names = ["root","unchecked"].map(x => "test/language/"+x+".js");
  const files = new Map(names.map(path => [path,{...row,path,flags,modes:modes(flags)}]));
  const {summary} = coverage({...corpus,files},[{...proof,path:names[0],modes:modes(flags)}]);
  const counts = {matched:1,disagreements:0,unobserved:0,diagnostics:0,unchecked:1};
  assert.deepEqual(summary.moduleOutcomes,{positive:counts});
  assert.ok(moduleTable(summary).includes("| All 2 modules | 1 | 0 | 0 | 0 | 1 |"));
  summary.moduleOutcomes.positive.unchecked = 0;
  assert.throws(() => moduleTable(summary));
  const scriptsOnly = coverage(corpus,[proof]).summary;
  assert.deepEqual(moduleTable(scriptsOnly),[]);
});

// Apply the collector's exact diagnostic counts to the isolated inventory.
function checkDiagnosticTotals(pending) {
  const script = readFileSync(new URL("./coverage.jq", import.meta.url), "utf8");
  const rule = script.match(/^def diagnosticTotals:[^]*?;$/m)?.[0];
  assert.ok(rule);
  const reasons = Object.keys(pending);
  const cases = [pending, ...reasons.map(k => ({...pending, [k]: pending[k] + 1}))];
  const accepted = JSON.parse(execFileSync("jq", ["-c", rule +
    "\nmap({summary:{pending:.}} | diagnosticTotals)"], {input:JSON.stringify(cases)}));
  assert.equal(accepted[0], true, JSON.stringify(pending));
  for (const [i,k] of reasons.entries()) assert.equal(accepted[i+1], false, k);
}

// Exercise the same global rule as the final collector before a full run.
// Evaluate every mode list in one jq process, including the wrong variants.
function checkDiagnosticModes(reports) {
  const script=readFileSync(new URL("./coverage.jq",import.meta.url),"utf8");
  const rule=script.match(/^def diagnosticModes:[^]*?;\s*$(?=\n\ndef modesAndDiagnostics:)/m)?.[0];
  assert.ok(rule);
  const alternatives=[[],["module"],["strict"],["sloppy"],["sloppy","strict"],["strict","sloppy"]];
  const rows=reports.flatMap(({profile})=>alternatives.map(modes=>({profile,modes})));
  const accepted=JSON.parse(execFileSync("jq",["-c",rule+
    "\nmap({diagnostics:{proofs:[.]}} | diagnosticModes)"],{input:JSON.stringify(rows)}));
  assert.equal(accepted.length,rows.length);
  for (const [i,item] of reports.entries()) {
    const index=i*alternatives.length;
    assert.deepEqual(alternatives.filter((_,j)=>accepted[index+j]),[item.modes],item.path);
  }
}

test("draft decorators cannot receive a conformance receipt on parser failure", () => {
  for (const [name,profile,sha256,features] of [
    ["decorator/syntax/class-valid/decorator-member-expr-private-identifier.js","decoratorPrivate",
      "171e072939203aaf69951149bc11d3c61716490462c37b4eedc6c3b01f1b11cd",["class","decorators"]],
    ["elements/syntax/valid/grammar-field-accessor.js","decoratorAccessor",
      "fe6d8eb0cfed156e4ca3184dca9632d6f028bd2abe5cefac3e7cc954b5ce5b50",["decorators","class"]],
  ]) {
    const path = "test/language/expressions/class/" + name;
    const original = {...row,path,sha256,features,flags:["generated"]};
    const proof = {path,profile,sha256,modes:original.modes};
    const inventory = {...corpus,files:new Map([[path,original]])};
    route(original,profile);
    assert.throws(()=>route(original,"positive"));
    assert.throws(()=>route({...original,features:features.toReversed()},profile));
    assert.throws(()=>route({...original,modes:["sloppy"]},profile));
    assert.throws(()=>coverage(inventory,[proof]));
    assert.throws(()=>coverage(inventory,[],[],[proof]));
    assert.throws(()=>coverage(inventory,[],[{...proof,profile:"classElements"}]));
    const {summary,rows} = coverage(inventory,[],[proof]);
    assert.equal(summary.totals.proved,0);
    assert.equal(summary.divergences.files,1);
    assert.match(differences(summary,rows),/Decorators and automatic accessors/);
  }
});

test("diagnostics have fixed sources, never count as conformance or engine disagreements", () => {
  const files = new Map(findings.map(f => {
    if (f.profile.startsWith("iteratorDraft")) {
      const includes = f.profile === "iteratorDraftEffects" ? ["compareArray.js"] : [];
      return [f.path, { ...row, path:f.path, sha256:f.sha256, features:["iterator-helpers"],
        includes, harness:[...row.harness,...includes] }];
    }
    if (f.profile === "decoratorYield") return [f.path,{
      ...row,path:f.path,sha256:f.sha256,flags:["generated","noStrict"],
      features:["class","decorators"],modes:["sloppy"],
    }];
    if (f.profile === "intlRelativePhrases") return [f.path,{ ...row,path:f.path,sha256:f.sha256,features:["Intl.RelativeTimeFormat"] }];
    if (f.profile === "intlCatalogEra") return [f.path,{ ...row,path:f.path,sha256:f.sha256,features:["Intl-enumeration","Intl.Era-monthcode"] }];
    if (f.profile === "intlMissing") return [f.path, { ...row, path:f.path, sha256:f.sha256, features:["Intl.Segmenter","BigInt"] }];
    if (f.profile === "dateClockPair") return [f.path, {
      ...row,path:f.path,sha256:f.sha256,features:[],
    }];
    if (f.profile === "proxyEnumerate") return [f.path, {
      ...row,path:f.path,sha256:f.sha256,features:["Proxy","Symbol","Symbol.iterator"],
      includes:["compareArray.js"],harness:[...row.harness,"compareArray.js"],
    }];
    if (f.profile === "forInResize") return [f.path, {
      ...row, path:f.path, sha256:f.sha256, includes:["resizableArrayBufferUtils.js"],
      harness:[...row.harness,"resizableArrayBufferUtils.js"],
    }];
    if (f.profile === "annexDuplicate") return [f.path, {
      ...row,path:f.path,sha256:f.sha256,flags:["noStrict"],modes:["sloppy"],features:[],
    }];
    if (f.profile === "annexGlobalCompletion") {
      const includes = ["fnGlobalObject.js","propertyHelper.js"];
      return [f.path, { ...row, path:f.path, sha256:f.sha256, flags:["generated","noStrict"], modes:["sloppy"],
        includes, harness:[...row.harness,...includes] }];
    }
    if (f.profile === "annexScriptCompletion") return [f.path, {
      ...row, path:f.path, sha256:f.sha256, flags:["generated","noStrict"], modes:["sloppy"],
    }];
    if (f.profile === "bufferLimit") {
      const features = [];
      if (f.path.includes("/SharedArrayBuffer/")) features.push("SharedArrayBuffer");
      if (f.path.includes("options-maxbytelength")) features.push("resizable-arraybuffer");
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],features}];
    }
    if (f.profile === "typedJoinFormat") {
      const includes=["testTypedArray.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],features:["TypedArray"],
        includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "typedLocaleResize") {
      const includes=["resizableArrayBufferUtils.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],features:["resizable-arraybuffer"],
        includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "typedPowerLimit") {
      const includes=["testTypedArray.js"];
      const features=f.path.includes("/ctors-bigint/") ? ["BigInt","TypedArray"]
        : f.path.includes("/ctors/") ? ["TypedArray"] : ["TypedArray","change-array-by-copy"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],features,
        includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "typedSortCalls") {
      const includes=["testTypedArray.js"];
      const features=f.path.includes("/BigInt/")?["BigInt","TypedArray"]:["TypedArray"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],features,includes,
        harness:[...row.harness,...includes]}];
    }
    if (f.profile === "typedSortDetach") {
      const includes=["testTypedArray.js","detachArrayBuffer.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],features:["TypedArray"],includes,
        harness:[...row.harness,...includes]}];
    }
    if (f.profile === "typedSortAdjust") {
      const includes=["compareArray.js","resizableArrayBufferUtils.js"];
      const features=["resizable-arraybuffer"];
      if (f.path.endsWith("/comparefn-shrink.js")) features.push("Array.prototype.includes");
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],features,includes,
        harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arraySortAdjust") {
      const includes=["compareArray.js","resizableArrayBufferUtils.js"];
      const features=["resizable-arraybuffer"];
      if (f.path.endsWith("/comparefn-shrink.js")) features.push("Array.prototype.includes");
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],features,includes,
        harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arrayLocaleResize") {
      const includes=["resizableArrayBufferUtils.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],features:["resizable-arraybuffer"],
        includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arrayLocaleElements") {
      const includes=[], features=[];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arrayLocaleStrict") {
      const includes=[], features=[];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:["onlyStrict"],modes:["strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arrayReserve") {
      const includes=[], features=f.path.includes("length-exceeding-array-length-limit")
        ? ["change-array-by-copy","exponentiation"] : /(?:proxied|species-undef)/.test(f.path) ? ["Proxy"] : [];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arrayHigh") {
      const includes=[], features=["exponentiation"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arrayHighList") {
      const includes=["compareArray.js"], features=f.path.includes("/toSpliced/")
        ? ["change-array-by-copy","exponentiation"] : ["exponentiation"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "intlDurationPower") {
      const includes=[], features=["Intl.DurationFormat"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "smTypedStable" || f.profile === "intlNumberLimits" || f.profile === "smInnerCaller" || f.profile === "stringReplaceMath") {
      const includes=[], features=[];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "smTypedPower") {
      const features=[], includes=["sm/non262-TypedArray-shell.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "intlNamedZoneAlias") {
      const includes=[], features=["canonical-tz"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "intlClockAlias") {
      const includes=[], features=["canonical-tz"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "intlZoneCase") {
      const includes=[], features=["canonical-tz"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "intlCalendarFallback") {
      const includes=[], features=["Intl.Era-monthcode"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "intlCalendarExtra") {
      const includes=[], features=["Intl.Era-monthcode"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "intlHourDefault") {
      const includes=[], features=[];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "intlCivilEra") {
      const includes=[], features=["Intl.Era-monthcode"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "intlLunarCompareDifference") {
      const includes=[], features=["Temporal","Intl.Era-monthcode"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "intlCanonicalPower") {
      const features=["Symbol"], includes=["compareArray.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "numericPower") {
      const includes=[], features=[];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arrayViewConcat") {
      const features=["Symbol.isConcatSpreadable"], includes=["compareArray.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "numericRadix") {
      const features=[], includes=[];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "numericMixed") {
      const features=[], includes=[];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arraySortAbort") {
      const features = f.path.includes("/toSorted/") ? ["change-array-by-copy"] : [], includes = [];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arraySortAbortLog") {
      const features = ["change-array-by-copy"], includes = ["compareArray.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "numericUnitsRadix") {
      const features=[], includes=["decimalToHexString.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "smClassNames") {
      const features=[], includes=["sm/assertThrowsValue.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "smClassCallback" || f.profile === "arraySortPairCalls") {
      const features=[], includes=[];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arraySortDelete") {
      const features=[], includes=["compareArray.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arrayWithLimits") {
      const features=["change-array-by-copy","exponentiation"], includes=[];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arraySparseExit") {
      const features=["exponentiation"], includes=[];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arraySparseProxy") {
      const features=["exponentiation"], includes=["compareArray.js","proxyTrapsHelper.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arraySparseSplice") {
      const features=["Symbol.species","exponentiation"], includes=["compareArray.js","proxyTrapsHelper.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "arrayJoinNumbers" || f.profile === "mathApprox") {
      const features=[], includes=[];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "typedSetSameGrow") {
      const includes=["testTypedArray.js","compareArray.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],
        features:["BigInt","TypedArray","resizable-arraybuffer"],includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile.startsWith("typedImmutableSet")) {
      const strict=f.profile==="typedImmutableSetStrict";
      const includes=["testTypedArray.js","compareArray.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[strict?"onlyStrict":"noStrict"],
        modes:[strict?"strict":"sloppy"],features:["TypedArray","immutable-arraybuffer"],includes,
        harness:[...row.harness,...includes]}];
    }
    if (f.profile.startsWith("iteratorProposal")) {
      const features=f.path.includes("/includes/")?["iterator-includes"]:["iterator-chunking"];
      if (f.profile==="iteratorProposalNoCoerce") features.push("generators");
      if (features[0]==="iterator-chunking" &&
          ["iteratorProposalSteps","iteratorProposalClosing","iteratorProposalInherited"].includes(f.profile)) features.push("class");
      if (features[0]==="iterator-chunking" && f.profile==="iteratorProposalConstruct") {
        features.push("generators");
        if (f.path.includes("/chunks/")) features.push("class");
      }
      const includes=f.profile==="iteratorProposalProperties"?["propertyHelper.js"]:[];
      if (f.profile==="iteratorProposalResult" && features[0]==="iterator-chunking") features.push("generators");
      if (f.profile==="iteratorProposalOrder" || f.profile==="iteratorProposalPlainArray") includes.push("compareArray.js");
      if (f.profile==="iteratorProposalExponent") {
        features.push("generators");
        if (f.path.includes("/chunks/")) features.push("exponentiation");
      }
      if (f.profile==="iteratorProposalForward") {
        features.push("generators");
        if (f.path.includes("/windows/")) features.push("class");
      }
      if (f.profile==="iteratorProposalInterleave") {
        features.push("generators");
        if (f.path.endsWith("advanced-in-parallel.js")) includes.push("compareArray.js");
      }
      if (f.profile==="iteratorProposalGroups") {
        features.push("generators");
        if (/\/(chunks|windows)-/.test(f.path)) includes.push("compareArray.js");
      }
      return [f.path,{...row,path:f.path,sha256:f.sha256,features,includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "iteratorPower") return [f.path, {
      ...row, path:f.path, sha256:f.sha256, features:["iterator-helpers"],
    }];
    if (f.profile === "privateExponent") return [f.path, {
      ...row, path:f.path, sha256:f.sha256, flags:["generated"], features:["exponentiation","class-fields-private"],
    }];
    if (f.profile === "classPrivateClosedStrict") return [f.path, {
      ...row, path: f.path, sha256: f.sha256, flags: ["onlyStrict"], modes: ["strict"],
      features: ["class","class-fields-private","class-fields-public","nonextensible-applies-to-private"],
    }];
    if (f.profile === "functionNativeSpellings") {
      const includes=["nativeFunctionMatcher.js"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,flags:[],modes:["sloppy","strict"],
        features:[],includes,harness:[...row.harness,...includes]}];
    }
    if (f.profile === "asyncRendering") return [f.path, {
      ...row, path: f.path, sha256: f.sha256, includes: ["nativeFunctionMatcher.js"],
      harness: [...row.harness, "nativeFunctionMatcher.js"],
    }];
    if (f.profile === "atomicWindow2023") return [f.path,{
      ...row,path:f.path,sha256:f.sha256,features:["Atomics"],flags:[],
      includes:["atomicsHelper.js"],harness:[...row.harness,"atomicsHelper.js"],
    }];
    if (f.profile.startsWith("atomicSuspend2023")) {
      const worker=f.profile.endsWith("Worker");
      const includes=worker?["atomicsHelper.js"]:[];
      const features=["Atomics",...(f.path.includes("/bigint/")?["BigInt"]:[]),"SharedArrayBuffer",
        ...(!worker && !f.path.endsWith("negative-timeout.js")?["Symbol","Symbol.toPrimitive"]:[]),
        "TypedArray"];
      return [f.path,{...row,path:f.path,sha256:f.sha256,features,includes,
        flags:worker?[]:["CanBlockIsTrue"],harness:[...row.harness,...includes]}];
    }
    if (["atomicBatch","atomicSignal","atomicFifo","atomicSleep2023","atomicTimeout2023","atomicWatch2023"].includes(f.profile)) return [f.path, {
      ...row, path:f.path, sha256:f.sha256, flags:[],
      features:["Atomics",...(f.path.includes("/bigint/") ? ["BigInt"] : []),"SharedArrayBuffer","TypedArray"],
      includes:["atomicsHelper.js"],harness:[...row.harness,"atomicsHelper.js"],
    }];
    if (["asyncAtomicRace","asyncAtomicPair","asyncAtomicLocation","asyncAtomicWake","asyncAtomicPoll","asyncAtomicWoken"].includes(f.profile)) return [f.path, {
      ...row, path:f.path, sha256:f.sha256, flags:["async"],
      features:f.profile==="asyncAtomicPoll" ? (f.path.endsWith("/true-for-timeout.js")
        ? ["Atomics.waitAsync","SharedArrayBuffer","TypedArray","Atomics",
            ...(f.path.includes("/bigint/") ? ["BigInt"] : []),
            "computed-property-names","Symbol","Symbol.toPrimitive","arrow-function"]
        : ["Atomics.waitAsync","TypedArray","SharedArrayBuffer","destructuring-binding","Atomics","arrow-function"])
        : ["Atomics.waitAsync","SharedArrayBuffer","TypedArray","Atomics",
          ...(f.path.includes("/bigint/") ? ["BigInt"] : []),"arrow-function","async-functions"],
      includes:["atomicsHelper.js"],harness:[...row.harness,"doneprintHandle.js","atomicsHelper.js"],
    }];
    if (f.profile === "intlTemporalLimitDifference" || f.profile === "intlTemporalWeekdayDifference" || f.profile === "intlTemporalArabicDifference" || f.profile === "intlTemporalWallDifference" || f.profile === "intlTemporalEraDifference" || f.profile === "temporalWallLimit") return [f.path, {
      ...row, path:f.path, sha256:f.sha256, features:["Temporal"],
    }];
    if (f.profile === "temporalClock") return [f.path, {
      ...row, path:f.path, sha256:f.sha256, features:["BigInt","Temporal"],
    }];
    if (f.profile === "asyncDynamicClock") return [f.path, {
      ...row, path:f.path, sha256:f.sha256, flags:["async"], features:["dynamic-import"],
      harness:[...row.harness,"doneprintHandle.js"],
    }];
    if (f.profile === "dynamicUnaryRejected" || f.profile === "dynamicCoveredRejected")
      return [f.path, { ...row, path: f.path, sha256: f.sha256, features: ["dynamic-import"] }];
    if (f.profile.startsWith("dynamicDiagnostic")) {
      const sloppy = f.profile.endsWith("Sloppy");
      return [f.path, { ...row, path: f.path, sha256: f.sha256, features: ["dynamic-import"],
        flags: sloppy ? ["generated","noStrict"] : ["generated"], modes: sloppy ? ["sloppy"] : ["sloppy","strict"] }];
    }
    if (f.profile.startsWith("regExpPairEdition")) {
      const indices = f.profile === "regExpPairEditionArray";
      const includes = indices ? ["compareArray.js"] : [];
      const features = indices ? ["regexp-match-indices"] : [];
      if (f.path.includes("/v-lastindex-")) features.push("regexp-v-flag");
      return [f.path,{...row, path:f.path, sha256:f.sha256, features, includes,
        harness:[...row.harness,...includes]}];
    }
    if (f.profile.startsWith("stringEdition")) {
      const method = f.path.split("/").at(-2);
      const includes = f.profile === "stringEditionArray" ? ["compareArray.js"] : [];
      const feature = "Symbol." + (method === "replaceAll" ? "replace" : method);
      return [f.path,{ ...row, path: f.path, sha256: f.sha256, features: [feature],
        includes, harness: [...row.harness,...includes] }];
    }
    if (f.profile === "moduleOrderEdition") return [f.path, {
      ...row, path: f.path, sha256: f.sha256, flags: ["module", "async"], modes: ["module"],
      features: ["top-level-await", "promise-with-resolvers"], includes: ["compareArray.js"],
      harness: [...row.harness,"doneprintHandle.js","compareArray.js"],
    }];
    if (["regExpLiteralRendering","regExpReplacementRendering","regExpFactoryRendering","regExpCaseRendering"].includes(f.profile)) return [f.path, {
      ...row, path:f.path, sha256:f.sha256, flags:[], features:f.path.includes("/replaceAll/")
        ? ["String.prototype.replaceAll","Symbol.replace"] : f.path.includes("/mongolian-vowel-") ? ["u180e"] : [],
    }];
    if (f.profile === "regExpStatementRendering") return [f.path, {
      ...row, path:f.path, sha256:f.sha256, flags:["generated"], features:f.path.includes("/eval-class-") ? ["class"] : [],
    }];
    if (f.profile === "asyncChainRejected") return [f.path, {
      ...row, path: f.path, sha256: f.sha256, flags: ["async"], features: ["optional-chaining"],
      includes: ["asyncHelpers.js"], harness: [...row.harness,"doneprintHandle.js","asyncHelpers.js"],
    }];
    const includes = f.profile === "dataViewDetachEdition" ? ["detachArrayBuffer.js"] : [];
    const asyncTest = f.profile === "promiseTailAsyncRejected";
    const flags = asyncTest ? ["async"] : [];
    const extra = asyncTest ? ["doneprintHandle.js"] : includes;
    return [f.path, { ...row, path: f.path, sha256: f.sha256, flags, includes, harness: [...row.harness, ...extra] }];
  }));
  const inventory = { ...corpus, files };
  const reports = findings.map((f,i) => ({ ...f, modes: files.get(f.path).modes,
    audit: Object.fromEntries(theoremNames(files.get(f.path), i, "diagnostics", f.profile).map(k => [k, []])) }));
  checkDiagnosticModes(reports);
  const { summary, rows } = coverage(inventory, [], [], [], reports);
  assert.equal(summary.totals.proved, 0);
  assert.equal(summary.kernel.files, 0);
  assert.equal(summary.divergences.files, 0);
  assert.equal(summary.moduleOutcomes.positive.diagnostics,1);
  assert.equal(summary.moduleOutcomes.positive.matched,0);
  assert.deepEqual(summary.findings, { files: 544, variants: 1035 });
  assert.equal(summary.pending["Swallowed assertion"],1);
  const omitted=reports.filter(f=>f.profile==="stringReplaceMath");
  assert.equal(omitted.length,1);
  assert.equal(unobservedDiagnosticModes(reports),2);
  const isolated=omitted.map(({profile,path})=>({
    row:files.get(path), profile, get source(){throw new Error("unexpected engine attempt");}
  }));
  assert.equal(unobservedDiagnosticModes(isolated),2);
  assert.equal(observeDiagnosticSelection(isolated,new Map()),0);
  checkDiagnosticTotals(summary.pending);
  assert.equal(summary.pending["Proposal difference"], 165);
  assert.equal(summary.pending["Implementation-defined rendering"], 42);
  assert.equal(summary.pending["Implementation-defined approximation"], 29);
  assert.equal(summary.pending["Relative time sign"], 12);
  assert.equal(summary.pending["Host assumption"], 122);
  assert.equal(summary.pending["Enumeration order"], 2);
  assert.equal(summary.pending["Global binding"], 2);
  assert.equal(summary.pending["Declaration completion"], 32);
  assert.equal(summary.pending["Switch completion"], 2);
  assert.equal(summary.pending["Edition difference"], 83);
  assert.equal(summary.pending["Unhandled rejection"], 52);
  assert.ok(rows.every(r => r.status === "pending"));
  const notes = differences(summary, rows);
  assert.match(notes, /Separate diagnostics/);
  assert.equal(notes.split("Node.js rejects @ before yield.").length-1,6);
  assert.equal(notes.split("Call 7 formats −1 second.").length-1,12);
  for (const {path} of reports.filter(r=>r.profile==="intlRelativePhrases")) {
    const {call,unit,value,asserted,signed,magnitude} = relativePhrasesDelta(path);
    assert.deepEqual([call,unit,value],[7,"second",-1]);
    if (path.includes("/formatToParts/")) assert.deepEqual([asserted,signed,magnitude],["length",3,2]);
    else {
      assert.equal(asserted,"value");
      assert.equal(signed,"-"+magnitude);
    }
  }
  assert.equal(notes.match(/Both waiters must register/g).length,4);
  assert.equal(notes.match(/Each waiter must register/g).length,2);
  assert.equal(notes.match(/The immutable buffer rejects/g).length,4);
  for (const item of reports.filter(f=>f.profile.startsWith("typedImmutableSet"))) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,item.profile),/diagnostic cannot receive coverage/);
    assert.throws(()=>coverage(inventory,[item]),/diagnostic cannot enter proof coverage/);
    for (const patch of [{flags:[]},{modes:["sloppy","strict"]},{features:[]},
      {includes:[]},{harness:[]},{sha256:""}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...inventory,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.match(/Proposal method/g).length,126);
  assert.equal(notes.match(/Two mapped values/g).length,1);
  assert.equal(notes.match(/The measured interval must reach/g).length,18);
  assert.equal(notes.match(/The polling loop checks/g).length,3);
  assert.equal(notes.match(/The waiter must enroll/g).length,2);
  assert.equal(notes.match(/The readiness counter can advance/g).length,6);
  assert.equal(notes.match(/FIFO applies to the wait list/g).length,4);
  assert.equal(notes.match(/A refused grow leaves BigInt/g).length,1);
  assert.equal(notes.split("Both sizes pass ToIndex. The assertions require the host to refuse the 7 PiB and 2^53 - 1 byte requests").length-1,4);
  for (const item of reports.filter(f=>f.profile==="bufferLimit")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"bufferBuild"),/diagnostic cannot receive coverage/);
    for (const patch of [{includes:["propertyHelper.js"]},{features:["other"]},{sha256:""},{modes:["strict"]},{flags:["onlyStrict"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("Both joins agree if Number formatting stays consistent across calls, including the value 2^53").length-1,2);
  for (const item of reports.filter(f=>f.profile==="typedJoinFormat")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"typedJoin"),/diagnostic cannot receive coverage/);
    for (const patch of [{includes:[]},{features:[]},{sha256:""},{modes:["strict"]},{flags:["onlyStrict"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("The length is captured before conversion and each element is read live. The expected text assumes ASCII decimal digits for the small integers").length-1,3);
  for (const item of reports.filter(f=>f.profile==="typedLocaleResize")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"typedLocaleFormat"),/diagnostic cannot receive coverage/);
    for (const patch of [{includes:[]},{features:[]},{sha256:""},{modes:["strict"]},{flags:["onlyStrict"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("Power evaluation produces the indicated exact number. Single-byte views also assume the host refuses the oversized allocation.").length-1,4);
  for (const item of reports.filter(f=>f.profile==="typedPowerLimit")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"typedWithCalls"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:[]},{includes:[]},{sha256:""},{modes:["strict"]},{flags:["onlyStrict"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("A sort comparison occurs. If the test logs calls, the log fits in an array.").length-1,4);
  for (const item of reports.filter(f=>f.profile==="typedSortCalls")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"typedSortGate"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:[]},{includes:[]},{sha256:""},{modes:["strict"]},{flags:["onlyStrict"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("At least one sort comparison occurs. The argument covers every permitted output permutation after detachment.").length-1,1);
  for (const item of reports.filter(f=>f.profile==="typedSortDetach")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"typedSortGate"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:[]},{includes:[]},{sha256:""},{modes:["strict"]},{flags:["onlyStrict"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("A comparison resizes the backing store. Growth assumes numeric order. Shrinkage admits any permutation.").length-1,2);
  for (const item of reports.filter(f=>f.profile==="typedSortAdjust")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"typedSortGate"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:[]},{includes:[]},{sha256:""},{modes:["strict"]},{flags:["onlyStrict"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("A comparison resizes the store during Array.prototype.sort. Growth assumes numeric order. Shrinkage admits any permutation.").length-1,2);
  for (const item of reports.filter(f=>f.profile==="arraySortAdjust")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"typedSortGate"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:[]},{includes:[]},{sha256:""},{modes:["strict"]},{flags:["onlyStrict"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("Borrowed locale conversion observes each live element, assuming ASCII digits for the numeric strings.").length-1,3);
  for (const item of reports.filter(f=>f.profile==="arrayLocaleResize")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"typedSortGate"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:[]},{includes:[]},{sha256:""},{modes:["strict"]},{flags:["onlyStrict"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("The host separator allows the locale result to fit in an ECMAScript string after all element calls.").length-1,2);
  assert.equal(notes.split("The host separator fits the result of both strict boolean receiver tests.").length-1,2);
  for (const item of reports.filter(f=>f.profile === "arrayLocaleElements" || f.profile === "arrayLocaleStrict")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("Powers of two in the source are exact. The proof distinguishes excessive array lengths from the safe integer limit.").length-1,10);
  for (const item of reports.filter(f=>f.profile === "arrayReserve")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("Exponentiation gives exactly 2^53. The proof follows the length write and any preceding sparse property changes.").length-1,9);
  assert.equal(notes.split("Exponentiation gives exactly 2^53. The proof checks the copied list and the exact sparse keys read, moved or deleted.").length-1,6);
  for (const item of reports.filter(f=>f.profile === "arrayHigh" || f.profile === "arrayHighList")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("The same boundary integer formats as infinity in decimal and as a finite value in hexadecimal. The first six comparisons pass before the hexadecimal assertion fails. The proof characterizes the rounding choices that would satisfy all twelve comparisons.").length-1,1);
  assert.equal(notes.split("For all integer lengths from 3 through 4096, stable sorting preserves the original order of the first three equal-key elements. The Script computes each length with an implementation-approximated power. An unconstrained length of zero would invalidate the first assertion.").length-1,1);
  assert.equal(notes.split("With exact powers of two at exponents 31 and 32 all 160 constructors throw RangeError. An alternative approximation can let the first Int8Array construction succeed.").length-1,1);
  assert.equal(notes.split("The draft needs valid times on both sides of an empty gap. At least one side is impossible here. The guarded interpretation and the observed engine throw RangeError for every call.").length-1,8);
  assert.equal(notes.split("The first PlainDate assertion requires a string beginning with 11. This host returns only the narrow era A. The separate parts assertions test for the presence of the era.").length-1,2);
  assert.equal(notes.split("The first assertion requires day 30 for a plain December 2011 date and time. The observed display for Pacific/Apia has day 31. A UTC control checks the formatter pattern.").length-1,4);
  assert.equal(notes.split("Formatting the minimum ISO PlainDate throws RangeError before the first display assertion. The civil projection uses the year of the era and does not clip the input to the legacy Date range.").length-1,4);
  assert.equal(notes.split("These weekday cases stop at the first lower-bound formatting call with RangeError. Independent checks use dates separated from the endpoints by whole Gregorian cycles.").length-1,4);
  assert.equal(notes.split("The maximum date is rendered with Arabic-Indic digits and passes both checks. The first lower-bound request then throws RangeError.").length-1,1);
  assert.equal(notes.split("The canonical-tz tests retain the registered input identifier. With primary identifiers the first mismatches are Australia/Sydney for Australia/Canberra and UTC for Etc/GMT.").length-1,2);
  assert.equal(notes.split("Kolkata and Calcutta give the same formatted instant. The old primary name fails the third check, the new primary name would fail the second and preserving each identifier satisfies all three.").length-1,1);
  assert.equal(notes.split("After 66 matching spellings the primary-name implementation replaces America/Argentina/Buenos_Aires with America/Buenos_Aires.").length-1,1);
  assert.equal(notes.split("Calendar replacement maps islamic to islamic-tbla in the proposal. The runtime keeps islamic, outside the test’s accepted set.").length-1,1);
  assert.equal(notes.split("The English locale accepts islamic-rgsa as an additional calendar. Keeping it changes the second assertion even with calendar replacement enabled.").length-1,1);
  assert.equal(notes.split("The Japanese locale uses h12 with hour12 enabled. The test assumes h11. Its first 23 assertions succeed before this preference affects the result.").length-1,1);
  assert.equal(notes.split("Two distinct islamic-civil era codes share the displayed label AH on this host. A Set of those labels has size one. The uniqueness check needs distinct translations for the two codes.").length-1,1);
  assert.equal(notes.split("Intl displays day 30 while Temporal reports day 29 on 2030-03-03 in the Chinese calendar. The first mismatch follows 1,186 passing assertions. The two APIs need matching calendar data for the comparison to hold.").length-1,1);
  assert.equal(notes.split("Both calls to Math.pow(2, 53) return finite values. The numeric predicate is checked for every finite output.").length-1,2);
  assert.equal(notes.split("The negative length built from Math.pow(2, 32) must convert to length zero. A positive length would visit the throwing getter at index 0.").length-1,1);
  assert.equal(notes.split("The test assumes that raising 2 to the 32nd power returns 4294967296. At the preceding binary64 value, subtracting one produces a noninteger that fails duration validation.").length-1,1);
  assert.equal(notes.split("Legacy caller access reveals the first async function in sloppy mode. Its failed assertion rejects the first promise. Strict Script evaluation produces two unhandled TypeErrors.").length-1,1);
  assert.equal(notes.split("The replacement would contain 2^35 UTF-16 units. With exact Math.pow the test expects 2^36 and catches its own failed assertion. These two modes have Lean diagnostics only. No engine allocation is attempted.").length-1,1);
  for (const item of reports.filter(f=>f.profile === "stringReplaceMath" || f.profile === "smInnerCaller" || f.profile === "intlDurationPower" || f.profile === "numericPower" || f.profile === "intlNumberLimits" || f.profile === "smTypedStable" || f.profile === "smTypedPower" || f.profile === "intlTemporalLimitDifference" || f.profile === "intlTemporalWeekdayDifference" || f.profile === "intlTemporalArabicDifference" || f.profile === "intlTemporalWallDifference" || f.profile === "intlTemporalEraDifference" || f.profile === "temporalWallLimit" || f.profile === "intlNamedZoneAlias" || f.profile === "intlClockAlias" || f.profile === "intlZoneCase" || f.profile === "intlCalendarFallback" || f.profile === "intlCalendarExtra" || f.profile === "intlHourDefault" || f.profile === "intlCivilEra" || f.profile === "intlLunarCompareDifference" || f.profile === "intlCanonicalPower")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:[base.features.includes("Temporal") ? "BigInt" : "Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("The typed view concatenation proof assumes that every computed remainder is an integer representable by the corresponding unsigned element type. The engine checks each observed divisor separately.").length-1,2);
  for (const item of reports.filter(f=>f.profile === "arrayViewConcat")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("These radix loops require exact conversion for the tested integers even in bases that permit an implementation-defined approximation.").length-1,6);
  for (const item of reports.filter(f=>f.profile === "numericRadix")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("These mixed-case parseInt tests require exact results at implementation-approximated radices.").length-1,2);
  for (const item of reports.filter(f=>f.profile === "numericMixed")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("Reaching the throwing comparison requires an implementation schedule with sufficiently many comparisons.").length-1,3);
  assert.equal(notes.split("Comparison counts depend on the host schedule. A throwing getter during collection preempts every comparison.").length-1,1);
  for (const item of reports.filter(f=>f.profile === "arraySortAbort" || f.profile === "arraySortAbortLog")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("This base-36 suffix loop requires parseInt to convert the prefix 1Z to exactly 71.").length-1,1);
  for (const item of reports.filter(f=>f.profile === "numericUnitsRadix")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("Counting both object conversions depends on at least one default comparison.").length-1,1);
  assert.equal(notes.split("The class comparator throws on the first call. The second assertion requires at least one comparison.").length-1,1);
  assert.equal(notes.split("The final computed setter depends on the spelling of /x/. The equivalent /[x]/ sends the assignment to a different setter.").length-1,1);
  for (const item of reports.filter(f=>f.profile === "smClassNames" || f.profile === "smClassCallback" || f.profile === "arraySortPairCalls")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("The expected write order needs a comparison, ascending output and successful buffer resizes. The initial deletion fails in either order.").length-1,1);
  for (const item of reports.filter(f=>f.profile === "arraySortDelete")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("The integer derived from exponentiation must lie outside the array bounds after index conversion.").length-1,2);
  for (const item of reports.filter(f=>f.profile === "arrayWithLimits")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("The exponentiation result must give the array-like length and the getter keys used by the throwing prefix.").length-1,2);
  for (const item of reports.filter(f=>f.profile === "arraySparseExit")) {
    const note = notes.split("\n").find(s=>s.includes("/"+item.path+") | Host assumption | "));
    assert.match(note,/getter keys used by the throwing prefix/);
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("The power of two gives the high keys used by the proxy traps before reverse throws.").length-1,1);
  for (const item of reports.filter(f=>f.profile === "arraySparseProxy")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("The power of two determines the clipped length and the species allocation before splice throws.").length-1,1);
  for (const item of reports.filter(f=>f.profile === "arraySparseSplice")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.split("The host must choose the expected shortest decimal spelling for the numbers observed in the four joins.").length-1,1);
  assert.equal(notes.split("The next higher value breaks the first approximation-dependent assertion.").length-1,4);
  for (const item of reports.filter(f=>f.profile === "mathApprox")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"mathSqrt"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},
      {phase:"runtime"},{type:"TypeError"},{modes:["strict"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  for (const item of reports.filter(f=>f.profile === "arrayJoinNumbers")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"arrayJoinGrowth"),/diagnostic cannot receive coverage/);
    for (const patch of [{features:["Temporal"]},{includes:["not-a-helper.js"]},{sha256:""},{modes:["sloppy"]},{flags:["generated"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  for (const item of reports.filter(f=>f.profile==="typedSetSameGrow")) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"typedSetSameResize"),/diagnostic cannot receive coverage/);
    for (const patch of [{includes:[]},{features:[]},{sha256:""},{modes:["strict"]},
        {flags:["onlyStrict"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.match(/The ES2023 timeout steps/g).length,15);
  assert.equal(notes.match(/A synchronous wait needs a measured interval/g).length,18);
  assert.equal(notes.match(/Notification counts only active waiters/g).length,5);
  assert.equal(notes.match(/A waiter at another index/g).length,2);
  for (const item of reports.filter(f=>f.profile.startsWith("atomicSuspend2023") ||
      ["atomicWindow2023","atomicSleep2023","atomicTimeout2023","atomicWatch2023"].includes(f.profile))) {
    const base=files.get(item.path);
    assert.throws(()=>route(base,"atomicViews"),/diagnostic cannot receive coverage/);
    for (const patch of [{modes:["strict"]},{features:[]},{flags:["async"]},{sha256:""},
        {includes:["sta.js"]},{harness:[]}]) {
      const changed=new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(()=>coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.match(/The signal can arrive/g).length,4);
  assert.equal(notes.match(/A notification before registration/g).length,2);
  for (const item of reports.filter(f => ["asyncAtomicRace","asyncAtomicPair","asyncAtomicLocation","asyncAtomicWake","asyncAtomicPoll","asyncAtomicWoken","atomicBatch","atomicFifo","atomicSignal"].includes(f.profile))) {
    const base = files.get(item.path);
    assert.throws(() => route(base,"asyncAtomicAgent"),/diagnostic cannot receive coverage/);
    for (const patch of [{flags:base.flags.length ? [] : ["async"]},{modes:["strict"]},{features:[]},
      {includes:[]},{harness:[]},{sha256:""}]) {
      const changed = new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(() => coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.match(/updated private cell both yield 1000/g).length, 2);
  assert.match(notes, /Five comparisons and \$DONE/);
  assert.match(notes,/At length one ES2025 gets and sets index 0/);
  assert.match(notes,/Equivalent RegExp source text can fail the fifth or sixth comparison/);
  assert.equal(notes.match(/Direct eval returns a RegExp/g).length,6);
  for (const item of reports.filter(f => f.profile === "regExpStatementRendering")) {
    const base = files.get(item.path);
    assert.throws(() => route(base,"regExpStatementEval"),/diagnostic cannot receive coverage/);
    for (const patch of [{flags:[]},{modes:["strict"]},{features:base.features.length ? [] : ["class"]},
      {includes:["compareArray.js"]},{harness:[]},{sha256:""}]) {
      const changed = new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(() => coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.equal(notes.match(/Borrowed casing observes different/g).length,4);
  assert.equal(notes.match(/Intrinsic RegExp construction exposes/g).length,4);
  assert.equal(notes.match(/RegExp spelling affects/g).length,2);
  assert.equal(notes.match(/Equivalent RegExp source spelling changes/g).length,8);
  for (const item of reports.filter(f => ["regExpLiteralRendering","regExpReplacementRendering","regExpFactoryRendering","regExpCaseRendering"].includes(f.profile))) {
    const base = files.get(item.path);
    assert.throws(() => route(base,"regExpStatementEval"),/diagnostic cannot receive coverage/);
    for (const patch of [{flags:["async"]},{modes:["strict"]},{features:base.features.length ? [] : ["u180e"]},
      {includes:["compareArray.js"]},{harness:[]},{sha256:""}]) {
      const changed = new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(() => coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  const display = reports.find(f => f.profile === "templateDisplay");
  const displayRow = files.get(display.path);
  assert.throws(() => route(displayRow,"templateSteps"),/diagnostic cannot receive coverage/);
  for (const patch of [{flags:["async"]},{modes:["sloppy"]},{features:["Proxy"]},{includes:["compareArray.js"]},{harness:[]},{sha256:""}]) {
    const changed = new Map(files);
    changed.set(display.path,{...displayRow,...patch});
    assert.throws(() => coverage({...corpus,files:changed},[],[],[],reports));
  }
  const arrow = reports.find(f => f.profile === "arrowTemplate");
  const original = files.get(arrow.path);
  assert.throws(() => route(original,"arrowEnvironment"),/diagnostic cannot receive coverage/);
  for (const patch of [{flags:["async"]},{modes:["sloppy"]},{features:["Proxy"]},{includes:["compareArray.js"]},{harness:[]},{sha256:""}]) {
    const changed = new Map(files);
    changed.set(arrow.path,{...original,...patch});
    assert.throws(() => coverage({...corpus,files:changed},[],[],[],reports));
  }
  const short = reports.find(f => f.profile === "arraySortShort");
  const sample = files.get(short.path);
  assert.throws(() => route(sample,"arrayAlphabet"),/diagnostic cannot receive coverage/);
  for (const patch of [{flags:["async"]},{modes:["strict"]},{features:["Proxy"]},{includes:["compareArray.js"]},{harness:[]},{sha256:""}]) {
    const changed = new Map(files);
    changed.set(short.path,{...sample,...patch});
    assert.throws(() => coverage({...corpus,files:changed},[],[],[],reports));
  }
  const orphan = reports.find(f => f.profile === "asyncChainRejected");
  const chain = files.get(orphan.path);
  assert.throws(() => route(chain,"asyncChainAwait"), /diagnostic cannot receive coverage/);
  for (const patch of [{flags:[]},{modes:["strict"]},{features:[]},{includes:[]},{harness:row.harness},{sha256:""}]) {
    const changed = new Map(files);
    changed.set(orphan.path,{...chain,...patch});
    assert.throws(() => coverage({...corpus,files:changed},[],[],[],reports));
  }
  assert.match(notes, /Four Math\.sin calls/);
  assert.equal(notes.match(/Sloppy completion equals the published function/g).length,2);
  assert.match(notes, /TypedArray indices visited as 012/);
  assert.equal(notes.match(/Whole surrogate pair as match 0/g).length, 4);
  assert.equal(notes.match(/At 2\^53 the engine/g).length, 6);
  const effect = reports.find(f => f.profile === "iteratorDraftEffects");
  for (const patch of [{includes:[]},{flags:["noStrict"]},{features:[]},{harness:row.harness},{sha256:""}]) {
    const changed = new Map(files);
    changed.set(effect.path, { ...files.get(effect.path), ...patch });
    assert.throws(() => coverage({ ...corpus, files:changed }, [], [], [], reports));
  }
  for (const item of reports.filter(f => f.profile === "blockSwitchResult")) {
    const base = files.get(item.path);
    assert.throws(() => route(base,"blockRedeclare"),/diagnostic cannot receive coverage/);
    for (const patch of [{flags:["onlyStrict"]},{modes:["sloppy"]},{sha256:""},{features:["class"]},
      {includes:["compareArray.js"]},{harness:[]},{phase:"parse"}]) {
      const changed = new Map(files);
      changed.set(item.path,{...base,...patch});
      assert.throws(() => coverage({...corpus,files:changed},[],[],[],reports));
    }
  }
  assert.match(notes,/The source spells Intl\.Segment\./);
  assert.match(notes,/Proxy keys visited as 012/);
  assert.match(notes,/A two-second gap fails the first assertion/);
  const clockPair = reports.find(f => f.profile === "dateClockPair");
  for (const patch of [{ includes:["compareArray.js"] },{ flags:["onlyStrict"] },{ modes:["strict"] },
    { harness:[] },{ features:["Temporal"] },{ sha256:"" }]) {
    const changed = new Map(files);
    changed.set(clockPair.path,{...files.get(clockPair.path),...patch});
    assert.throws(() => coverage({...corpus,files:changed},[],[],[],reports));
  }
  const proxyKeys = reports.find(f => f.profile === "proxyEnumerate");
  for (const patch of [{ includes:[] },{ flags:["noStrict"] },{ modes:["strict"] },
    { harness:row.harness },{ features:["Proxy"] },{ sha256:"" }]) {
    const changed = new Map(files);
    changed.set(proxyKeys.path,{...files.get(proxyKeys.path),...patch});
    assert.throws(() => coverage({...corpus,files:changed},[],[],[],reports));
  }
  const resize = reports.find(f => f.profile === "forInResize");
  for (const patch of [{ includes:[] },{ flags:["noStrict"] },{ harness:row.harness },{ sha256:"" }]) {
    const changed = new Map(files);
    changed.set(resize.path, { ...files.get(resize.path), ...patch });
    assert.throws(() => coverage({ ...corpus, files:changed }, [], [], [], reports));
  }
  assert.match(notes, /Missing Promise executor leaves a TypeError rejection/);
  assert.equal(notes.match(/another permitted NativeFunction spelling/g).length, 12);
  assert.equal(notes.match(/V8 matches all 11 functions/g).length, 1);
  assert.equal(notes.match(/Private field installed on a nonextensible receiver/g).length, 2);
  const closed = reports.find(f => f.profile === "classPrivateClosedStrict");
  for (const patch of [{ modes: ["sloppy"] }, { flags: [] }, { features: ["class"] },
    { includes: ["propertyHelper.js"] }]) {
    const changed = new Map(files);
    changed.set(closed.path, { ...files.get(closed.path), ...patch });
    assert.throws(() => coverage({ ...corpus, files: changed }, [], [], [], reports));
  }
  const spellings = reports.find(f => f.profile === "functionNativeSpellings");
  for (const patch of [{flags:["raw"]},{features:["Proxy"]},{modes:["strict"]},{harness:[]}]) {
    const changed = new Map(files);
    changed.set(spellings.path, {...files.get(spellings.path), ...patch});
    assert.throws(() => coverage({...corpus, files:changed},[],[],[],reports));
  }
  const rendering = reports.find(f => f.profile === "asyncRendering");
  for (const patch of [{ flags: ["async"] }, { includes: [] }, { harness: row.harness },
    { modes: ["strict"] }, { phase: "runtime" }]) {
    const changed = new Map(files);
    changed.set(rendering.path, { ...files.get(rendering.path), ...patch });
    assert.throws(() => coverage({ ...corpus, files: changed }, [], [], [], reports));
  }
  assert.match(notes, /Clock enclosure checked per sample/);
  assert.match(notes, /Successful with bounded monotone readings that advance beyond 100 ms/);
  assert.equal(notes.match(/Symbol\.(?:match|replace|search|split)/g).length,23);
  assert.equal(notes.match(/TypeError after detachment/g).length, 2);
  assert.equal(notes.match(/TypeError on an attached/g).length, 4);
  assert.match(notes, /rejection-order\.js/);
  assert.match(notes, /Parent before leaf/);
  assert.equal(notes.match(/Two unhandled import rejections/g).length, 11);
  assert.equal(notes.match(/One unhandled import rejection/g).length, 11);
  assert.equal(notes.match(/Eight unhandled import rejections/g).length, 1);
  assert.equal(notes.match(/Three unhandled import rejections/g).length, 1);
  for (const profile of ["dynamicUnaryRejected", "dynamicCoveredRejected"]) {
    const item = reports.find(f => f.profile === profile);
    for (const patch of [{ flags:["generated"] }, { features:[] }, { includes:["compareArray.js"] },
      { modes:["strict","sloppy"] }, { harness:[] }]) {
      const changed = new Map(files);
      changed.set(item.path, { ...files.get(item.path), ...patch });
      assert.throws(() => coverage({ ...corpus, files:changed }, [], [], [], reports));
    }
  }
  const order = reports.find(f => f.profile === "moduleOrderEdition");
  for (const patch of [{ modes: ["strict","sloppy"] }, { features: ["top-level-await"] },
    { flags: ["async"] }, { includes: [] }, { harness: row.harness }]) {
    const corrupted = new Map(files);
    corrupted.set(order.path, { ...files.get(order.path), ...patch });
    assert.throws(() => coverage({ ...corpus, files: corrupted }, [], [], [], reports));
  }
  const detached = reports.find(f => f.profile === "dataViewDetachEdition");
  for (const patch of [{ includes: [] }, { harness: row.harness }]) {
    const corrupted = new Map(files);
    corrupted.set(detached.path, { ...files.get(detached.path), ...patch });
    assert.throws(() => coverage({ ...corpus, files: corrupted }, [], [], [], reports));
  }
  for (const f of reports) {
    assert.throws(() => route(files.get(f.path), "positive"));
    assert.throws(() => coverage(inventory, [{ ...f, profile: "positive" }]));
    assert.throws(() => coverage(inventory, [], [f]));
    const wrongModes = f.modes.length === 1 && f.modes[0] === "strict" ? ["sloppy"] : ["strict"];
    for (const patch of [{ profile: "positive" }, { sha256: "forged" }, { modes: wrongModes }]) {
      assert.throws(() => coverage(inventory, [], [], [], [{ ...f, ...patch }]));
    }
  }
  assert.throws(() => coverage(inventory, [], [], [], [...reports, reports[0]]));
});

const syntax = "negative:\r  phase: parse\r  type: SyntaxError";

test("foreign array transfers visit exactly the constructors selected by the helper", () => {
  function run(source, skipBigUint = false) {
    const ctx = scriptContext();
    const { observe, check } = foreignArrayHost(ctx);
    new Script(`
      var typedArrayConstructors = [Float32Array, Float64Array, Int8Array, Uint8Array,
        Uint8ClampedArray, Int16Array, Uint16Array, Int32Array, Uint32Array];
      if (typeof Float16Array !== "undefined") typedArrayConstructors.push(Float16Array);
      function testWithTypedArrayConstructors(f) { typedArrayConstructors.forEach(f); }
      function testWithBigIntTypedArrayConstructors(f) { f(BigInt64Array); if (!${skipBigUint}) f(BigUint64Array); }
    `).runInContext(ctx);
    observe();
    new Script("var g = $262.createRealm().global; " + source).runInContext(ctx);
    return check();
  }
  const visit = `(function (TA) {
    const buffer = new g[TA.name](1).buffer;
    if (g.TypeError === TypeError || g.Array === Array || g[TA.name] === TA) throw 1;
    $262.detachArrayBuffer(buffer);
    if (!buffer.detached) throw 2;
  });`;
  assert.equal(run("testWithBigIntTypedArrayConstructors" + visit), 2);
  assert.equal(run("testWithTypedArrayConstructors" + visit), typeof Float16Array === "undefined" ? 9 : 10);
  assert.throws(() => run("testWithBigIntTypedArrayConstructors" + visit, true), /incomplete constructor traversal/);
  assert.throws(() => run(""), /missing constructor traversal/);
  assert.throws(() => run("$262.createRealm();"), /unexpected extra realm/);
  assert.throws(() => run("$262.detachArrayBuffer(new g.ArrayBuffer(2));"), /outside constructor/);
  assert.throws(() => run("testWithBigIntTypedArrayConstructors(() => {});"), /one transfer/);
  assert.throws(() => run("testWithBigIntTypedArrayConstructors(T => $262.detachArrayBuffer(new T(1).buffer));"),
    /expected foreign ArrayBuffer/);
});

test("indexed updates detach one local buffer per constructor without a realm factory", () => {
  const profile = "typedArrayUpdateDetach";
  const helpers = new Map([
    ["assert.js",""], ["sta.js",""],
    ["testTypedArray.js", `
      var typedArrayConstructors = [Float32Array, Float64Array, Int8Array, Uint8Array,
        Uint8ClampedArray, Int16Array, Uint16Array, Int32Array, Uint32Array];
      if (typeof Float16Array !== "undefined") typedArrayConstructors.push(Float16Array);
      function testWithTypedArrayConstructors(f) { typedArrayConstructors.forEach(f); }
      function testWithBigIntTypedArrayConstructors(f) { f(BigInt64Array); f(BigUint64Array); }
    `],
    ["detachArrayBuffer.js", "function $DETACHBUFFER(b) { $262.detachArrayBuffer(b); }"],
  ]);
  const run = source => observe({
    ...file(source, "includes: [testTypedArray.js, detachArrayBuffer.js]"), profile,
  }, helpers);
  const visit = `(function (TA) {
    if ("createRealm" in $262) throw 1;
    const buffer = new TA(3).buffer;
    $DETACHBUFFER(buffer);
    if (!buffer.detached) throw 2;
  });`;
  const big = "testWithBigIntTypedArrayConstructors";
  assert.equal(run(big + visit), 2);
  assert.equal(run("testWithTypedArrayConstructors" + visit), 2);
  assert.throws(() => run(""), /missing constructor traversal/);
  assert.throws(() => run("$DETACHBUFFER(new ArrayBuffer(1));"), /outside constructor/);
  assert.throws(() => run(big + visit + big + visit), /duplicate constructor traversal/);
  assert.throws(() => run(big + "(T => {});"), /one transfer/);
  assert.throws(() => run(big + "(T => {const b=new T(1).buffer; $DETACHBUFFER(b); $DETACHBUFFER(b);});"),
    /repeated ArrayBuffer/);
  assert.throws(() => run(big + "(T => $DETACHBUFFER(Object.create(null)));"), /expected local/);
});

test("DataView detachment captures realm-local intrinsics and leaves other buffers attached", () => {
  const ctx = scriptContext();
  const check = detachHost(ctx);
  assert.throws(check, /missing ArrayBuffer detachment/);
  const result = new Script(`
    const first = new ArrayBuffer(4), second = new ArrayBuffer(4);
    const view = new DataView(first), sibling = new Uint8Array(first);
    const transfer = $262.detachArrayBuffer;
    ArrayBuffer.prototype.transfer = null;
    Reflect.apply = null;
    function throws(f, ctor) {
      try { f(); } catch (e) { return e.constructor === ctor && e instanceof ctor; }
      return false;
    }
    transfer instanceof Function && transfer(first) === undefined &&
      first.byteLength === 0 && view.buffer === first && sibling.byteLength === 0 &&
      second.byteLength === 4 && new DataView(second).getUint8(0) === 0 &&
      throws(() => view.getUint8(0), TypeError) &&
      throws(() => view.getUint8(-1), RangeError) &&
      throws(() => transfer({}), TypeError) &&
      throws(() => transfer(new SharedArrayBuffer(4)), TypeError) &&
      throws(() => transfer(first), TypeError);
  `).runInContext(ctx, { timeout: 1000 });
  assert.equal(result, true);
  check();
  assert.equal(new Script('"$262" in globalThis').runInContext(scriptContext()), false);
});

for (const profile of ["typedArrayDetach", "typedArrayIndexDetach", "typedArrayOrdinaryDetach", "typedArrayDeleteDetach"]) {
  test(`${profile} requires both ordered helpers and a fresh host`, () => {
    const tags = "includes: [testTypedArray.js, detachArrayBuffer.js]";
    const item = {
      ...file("const a = new Uint16Array(2); $DETACHBUFFER(a.buffer); if (a.length !== 0) throw 1;", tags),
      profile,
    };
    const helpers = new Map([
      ["assert.js",""], ["sta.js",""], ["testTypedArray.js",""],
      ["detachArrayBuffer.js", "function $DETACHBUFFER(b) { $262.detachArrayBuffer(b); }"],
    ]);
    route(item.row, item.profile);
    assert.equal(observe(item, helpers), 2);
    assert.throws(() => observe({ ...item, source: "" }, helpers), /missing ArrayBuffer detachment/);
    assert.throws(() => observe({ ...item, profile: "dataViewDetach" }, helpers));
    for (const invalid of [
      "", "includes: [testTypedArray.js]", "includes: [detachArrayBuffer.js]",
      "includes: [detachArrayBuffer.js, testTypedArray.js]", tags + "\rflags: [noStrict]",
    ]) assert.throws(() => route(file("", invalid).row, item.profile));
  });
}

test("primitive Symbol writes and async generator queues use the requested modes", () => {
  for (const [profile, flag] of [["symbolWriteSloppy", "noStrict"], ["symbolWriteStrict", "onlyStrict"],
      ["symbolAutoBoxSloppy", "noStrict"], ["symbolAutoBoxStrict", "onlyStrict"],
      ["asyncGeneratorQueue", "async"]]) {
    const tags = "flags: [" + flag + "]";
    route(file("", tags).row, profile);
    for (const other of ["", "async", "onlyStrict", "noStrict", "generated, async"]) {
      if (other !== flag) assert.throws(() => route(file("", "flags: [" + other + "]").row, profile));
    }
    assert.throws(() => route(file("", tags + "\rincludes: [propertyHelper.js]").row, profile));
  }
});

test("concurrent generator clients require async-iteration and the matching helper", () => {
  const base = "flags: [async]\rfeatures: [async-iteration]";
  for (const [profile, extra] of [["asyncGeneratorGetter", ""], ["asyncGeneratorBrand", ""], ["asyncGeneratorRequests", ""],
      ["asyncGeneratorAwaitRequests", "\rincludes: [asyncHelpers.js]"]]) {
    route(file("", base + extra).row, profile);
    for (const wrong of [base.replace("async-iteration", "generators") + extra,
      base.replace("[async]", "[generated, async]") + extra, base + "\rincludes: [compareArray.js]",
      extra ? base : base + "\rincludes: [asyncHelpers.js]"]) {
      assert.throws(() => route(file("", wrong).row, profile));
    }
  }
});

test("returned functions, async delegation and spread require generated, async and the matching comparison helper", () => {
  for (const [profile, tag] of [["asyncReturned", ""], ["asyncYieldStar", ""], ["asyncSpread", ""], ["asyncSpreadCompare", "\rincludes: [compareArray.js]"]]) {
    route(file("", "flags: [generated, async]" + tag).row, profile);
    for (const flags of ["[async]", "[generated]", "[generated, async, onlyStrict]"]) {
      assert.throws(() => route(file("", "flags: " + flags + tag).row, profile));
    }
    const wrong = tag ? "" : "\rincludes: [compareArray.js]";
    assert.throws(() => route(file("", "flags: [generated, async]" + wrong).row, profile));
  }
});

test("indexed reads and Promise helpers reject missing, additional or incompatible capabilities", () => {
  for (const [profile, yaml, wrong] of [
    ["typedArrayDelete", "includes: [testTypedArray.js]", "includes: [testTypedArray.js, detachArrayBuffer.js]"],
    ["typedArrayOrdinary", "includes: [testTypedArray.js]", "includes: [testTypedArray.js, detachArrayBuffer.js]"],
    ["typedArrayIndex", "includes: [testTypedArray.js]", "includes: [testTypedArray.js, detachArrayBuffer.js]"],
    ["promiseSurface", "", "includes: [propertyHelper.js]"],
    ["promiseSurfaceHelper", "includes: [propertyHelper.js]", "includes: [isConstructor.js]"],
    ["promiseSurfaceConstructor", "includes: [isConstructor.js]", ""],
    ["promiseLift", "", "includes: [isConstructor.js]"],
    ["ownCheck", "", "includes: [propertyHelper.js]"],
    ["intrinsicOwn", "", "includes: [propertyHelper.js]"],
    ["objectLineage", "", "includes: [propertyHelper.js]"],
    ["objectBox", "", "includes: [propertyHelper.js]"],
    ["legacyAccessors", "", "includes: [propertyHelper.js]"],
    ["legacyAccessorsHelper", "includes: [propertyHelper.js]", ""],
    ["objectCreate", "", "includes: [propertyHelper.js]"],
    ["objectCreateTail", "", "includes: [propertyHelper.js]"],
    ["objectCreateHelper", "includes: [propertyHelper.js]", ""],
    ["symbolDescriptor", "includes: [propertyHelper.js]", ""],
    ["symbolRegistry", "", "includes: [propertyHelper.js]"],
    ["wrapperConversion", "", "includes: [propertyHelper.js]"],
    ["objectLocale", "", "includes: [propertyHelper.js]"],
    ["objectLocaleHelper", "includes: [propertyHelper.js]", ""],
    ["boxedMethod", "", "includes: [propertyHelper.js]"],
    ["objectTag", "", "includes: [propertyHelper.js]"],
    ["stringMethod", "", "includes: [propertyHelper.js]"],
    ["methodTraits", "", "includes: [propertyHelper.js]"],
    ["methodReadonly", "includes: [propertyHelper.js]", ""],
    ["compoundMissing", "", "includes: [propertyHelper.js]"],
    ["update", "", "includes: [propertyHelper.js]"],
    ["stringExpression", "", "includes: [propertyHelper.js]"],
    ["stringGetter", "", "includes: [propertyHelper.js]"],
    ["stringObserver", "", "includes: [propertyHelper.js]"],
    ["stringSplit", "", "includes: [propertyHelper.js]"],
    ["assignmentDescriptor", "", "includes: [propertyHelper.js]"],
    ["stringReplace", "", "includes: [propertyHelper.js]"],
    ["assignmentProperty", "", "includes: [propertyHelper.js]"],
    ["assignmentVariable", "", "includes: [propertyHelper.js]"],
    ["stringBuild", "", "includes: [propertyHelper.js]"],
    ["updateCoerce", "", "includes: [propertyHelper.js]"],
    ["updateAccess", "", "includes: [propertyHelper.js]"],
    ["stringForm", "", "includes: [propertyHelper.js]"],
    ["compoundName", "", "includes: [propertyHelper.js]"],
    ["compoundAccess", "", "includes: [propertyHelper.js]"],
    ["compound", "", "includes: [propertyHelper.js]"],
    ["stringPosition", "", "includes: [propertyHelper.js]"],
    ["stringCalls", "", "includes: [propertyHelper.js]"],
    ["stringRegExp", "", "includes: [propertyHelper.js]"],
    ["stringSearch", "", "includes: [propertyHelper.js]"],
    ["symbolConversion", "", "includes: [propertyHelper.js]"],
    ["symbolInstance", "", "includes: [propertyHelper.js]"],
    ["symbolMethod", "", "includes: [propertyHelper.js]"],
    ["primitiveProto", "", "includes: [propertyHelper.js]"],
    ["primitiveDescriptor", "includes: [propertyHelper.js]", ""],
    ["primitiveConstructor", "includes: [isConstructor.js]", ""],
    ["primitiveNew", "", "includes: [isConstructor.js]"],
    ["bigIntMethod", "", "includes: [propertyHelper.js]"],
    ["bigIntWidth", "", "includes: [testTypedArray.js]"],
    ["bigIntConversion", "", "includes: [testTypedArray.js]"],
    ["intrinsicIntegrity", "", "includes: [propertyHelper.js]"],
    ["intrinsicType", "", "includes: [propertyHelper.js]"],
    ["enumerateTraps", "includes: [proxyTrapsHelper.js]", "includes: [compareArray.js]"],
    ["enumerateTrapsCompare", "includes: [compareArray.js]", "includes: [proxyTrapsHelper.js]"],
    ["typedArrayBigConversion", "includes: [testTypedArray.js]", "includes: [testTypedArray.js, detachArrayBuffer.js]"],
    ["enumerateProxy", "", "includes: [compareArray.js]"],
    ["typedArrayUpdateDetach", "includes: [testTypedArray.js, detachArrayBuffer.js]", "includes: [testTypedArray.js]"],
    ["enumerate", "", "includes: [compareArray.js]"],
    ["enumerateCompare", "includes: [compareArray.js]", ""],
    ["intrinsicVerify", "includes: [propertyHelper.js]", ""],
    ["promiseTail", "", "includes: [propertyHelper.js]"],
    ["promiseIdentity", "", "includes: [propertyHelper.js]"],
    ["promiseFollow", "", "includes: [propertyHelper.js]"],
    ["typedArrayUpdate", "includes: [testTypedArray.js]", ""],
    ["typedArrayDirectWrite", "", "includes: [testTypedArray.js]"],
    ["promiseLiftConstructor", "includes: [isConstructor.js]", ""],
  ]) {
    route(file("", yaml).row, profile);
    assert.throws(() => route(file("", wrong).row, profile));
    assert.throws(() => route(file("", yaml + "\rflags: [onlyStrict]").row, profile));
  }
});

test("generated identifier references preserve the noStrict distinction", () => {
  const path = "test/language/expressions/assignmenttargettype/simple-basic-identifierreference-";
  const a = { ...file("", "flags: [generated]").row, path: path + "await.js" };
  const b = { ...file("", "flags: [generated, noStrict]").row, path: path + "eval.js" };
  route(a,"assignmentVariable");
  route(b,"assignmentGlobal");
  assert.throws(() => route(a,"assignmentGlobal"));
  assert.throws(() => route(b,"assignmentVariable"));
  assert.throws(() => route({ ...a, flags: [] },"assignmentVariable"));
  assert.throws(() => route({ ...b, flags: ["noStrict"] },"assignmentGlobal"));
});

test("generated member assignments require both Script modes and just the default harness", () => {
  const row = file("", "flags: [generated]").row;
  route(row, "memberIdentifier");
  for (const change of [{flags: []}, {flags: ["generated","onlyStrict"]}, {includes: ["propertyHelper.js"]},
    {modes: ["sloppy"]}, {features: ["cross-realm"]}]) {
    assert.throws(() => route({ ...row, ...change }, "memberIdentifier"));
  }
});

test("integer-indexed delete preserves the Script strictness specified by the file", () => {
  const row = flags => file("", "includes: [testTypedArray.js]\rflags: [" + flags + "]").row;
  for (const [profile, flag] of [["typedArrayDeleteStrict", "onlyStrict"], ["typedArrayDeleteSloppy", "noStrict"]]) {
    route(row(flag), profile);
    for (const other of ["", "onlyStrict", "noStrict", "generated"]) {
      if (other !== flag) assert.throws(() => route(row(other), profile));
    }
    assert.throws(() => route(row(flag), "typedArrayDelete"));
  }
});

test("a routed DataView test receives the detach hook and each mode must use it", () => {
  const meta = "includes: [detachArrayBuffer.js]";
  const item = {
    ...file("const b = new ArrayBuffer(3); $DETACHBUFFER(b); if (b.byteLength) throw 1;", meta),
    profile: "dataViewDetach",
  };
  const helpers = new Map([
    ["assert.js", ""], ["sta.js", ""],
    ["detachArrayBuffer.js", "function $DETACHBUFFER(buffer) { $262.detachArrayBuffer(buffer); }"],
  ]);
  route(item.row, item.profile);
  assert.equal(observe(item, helpers), 2);
  route(item.row, "dataViewConstructDetach");
  assert.equal(observe({ ...item, profile: "dataViewConstructDetach" }, helpers), 2);
  assert.throws(() => route(item.row, "dataViewConstruct"));
  assert.throws(() => route(file("").row, "dataViewConstructDetach"));
  assert.throws(() => observe({ ...item, profile: "dataViewRange" }, helpers), { name: "ReferenceError" });
  assert.throws(() => observe({ ...item, source: "try { $DETACHBUFFER({}) } catch {}" }, helpers),
    /missing ArrayBuffer detachment/);
  assert.throws(() => observe({
    ...item, source: "if ((function() { return this; })()) $DETACHBUFFER(new ArrayBuffer(1));",
  }, helpers), /missing ArrayBuffer detachment/);
  for (const extra of ["flags: [async]\r", "flags: [onlyStrict]\r", "flags: [generated]\r"]) {
    assert.throws(() => route(file("", extra + meta).row, item.profile));
  }
  for (const row of [file("").row, file("", "includes: [propertyHelper.js]").row]) {
    assert.throws(() => observe({ ...item, row }, helpers));
  }
});

test("the async promise profiles check both their modes and their named helpers", () => {
  for (const flags of ["[async]", "[async, onlyStrict]", "[async, noStrict]"]) {
    const asyncRow = file("", "flags: " + flags).row;
    const withHelper = file("", "flags: " + flags + "\rincludes: [promiseHelper.js]").row;
    route(asyncRow, "asyncPromiseReaction");
    assert.throws(() => route(withHelper, "asyncPromiseReaction"));
    assert.throws(() => route(asyncRow, "asyncPromiseInputsHelper"));
    if (flags === "[async]") {
      route(asyncRow, "asyncPromiseMixed");
      route(withHelper, "asyncPromiseMixedHelper");
      assert.throws(() => route(asyncRow, "asyncPromiseMixedHelper"));
      assert.throws(() => route(withHelper, "asyncPromiseMixed"));
      route(asyncRow, "asyncPromiseInputs");
      route(withHelper, "asyncPromiseInputsHelper");
      route(withHelper, "asyncPromiseReactionHelper");
    } else {
      assert.throws(() => route(asyncRow, "asyncPromiseMixed"));
      assert.throws(() => route(withHelper, "asyncPromiseMixedHelper"));
      assert.throws(() => route(asyncRow, "asyncPromiseInputs"));
      assert.throws(() => route(withHelper, "asyncPromiseReactionHelper"));
    }
  }
});

test("with scopes and typed array conversions have disjoint execution environments", () => {
  const scope = file("", "flags: [noStrict]").row;
  const views = file("", "includes: [byteConversionValues.js, testTypedArray.js]").row;
  route(scope, "withScope");
  route(scope, "withScopeTail");
  route(views, "typedArrayConversion");
  for (const profile of ["withScope", "withScopeTail", "typedArrayConversion"]) {
    for (const extra of ["", "flags: [onlyStrict]", "includes: [testTypedArray.js, byteConversionValues.js]",
      "includes: [byteConversionValues.js]", "flags: [noStrict]\nincludes: [byteConversionValues.js, testTypedArray.js]"]) {
      assert.throws(() => route(file("", extra).row, profile));
    }
  }
  assert.throws(() => route(views, "withScope"));
  assert.throws(() => route(scope, "typedArrayConversion"));
});

test("script profiles require the precise helper chosen by the proof", () => {
  const groups = [
    ["typedArrayConcrete", ""], ["typedArrayConcreteProperty", "propertyHelper.js"],
    ["typedArrayConcreteConstructor", "isConstructor.js"],
    ["errorFamily", ""], ["errorFamilyConstructor", "isConstructor.js"],
    ["errorFamilyProperty", "propertyHelper.js"], ["dataViewBytes", ""],
    ["generatorMeta", ""], ["generatorMetaConstructor", "isConstructor.js"],
    ["generatorMetaProperty", "propertyHelper.js"],
    ["proxyCreate", ""], ["proxyCreateConstructor", "isConstructor.js"],
    ["proxyCreateProperty", "propertyHelper.js"], ["proxyEffects", ""],
    ["dataViewHelpers", "isConstructor.js"], ["dataViewHelpersProperty", "propertyHelper.js"],
    ["proxyCall", ""], ["proxyCallHelper", "proxyTrapsHelper.js"], ["proxyPrototype", ""],
    ["dataViewAccess", ""], ["dataViewAccessProperties", "propertyHelper.js"],
    ["dataViewConversion", "byteConversionValues.js"],
    ["dataViewShared", ""], ["dataViewPrimitive", ""], ["promiseExecutor", ""],
    ["promiseCallable", ""], ["promiseCallableConstructor", "isConstructor.js"],
    ["promiseCallableProperty", "propertyHelper.js"],
    ["promiseFlow", ""], ["promiseBarrier", ""], ["promiseBarrierHelper", "promiseHelper.js"],
    ["promiseStatic", ""], ["dataViewDirect", ""], ["dataViewConstruct", ""],
    ["yieldSpread", ""], ["yieldSpreadCompare", "compareArray.js"],
  ];
  for (const [profile, expected] of groups) {
    for (const helper of new Set(groups.map(([, name]) => name))) {
      const sample = file("", helper ? "includes: [" + helper + "]" : "").row;
      if (helper === expected) route(sample, profile);
      else assert.throws(() => route(sample, profile));
    }
  }
});

test("Promise iterator clients require both modes and the async harness alone", () => {
  const asyncFile = file("", "flags: [async]").row;
  route(asyncFile, "asyncPromisePrototype");
  route(asyncFile, "asyncPromiseIter");
  route(asyncFile, "asyncPromiseInvoke");
  for (const input of [
    row, file("", "flags: [async, onlyStrict]").row,
    file("", "flags: [async]\rincludes: [promiseHelper.js]").row,
    file("", "flags: [generated, async]").row,
    { ...asyncFile, harness: row.harness }, { ...asyncFile, modes: ["sloppy"] },
  ]) {
    assert.throws(() => route(input, "asyncPromisePrototype"));
    assert.throws(() => route(input, "asyncPromiseIter"));
    assert.throws(() => route(input, "asyncPromiseInvoke"));
  }
});

test("generator calls, async classes and argument maps require their own harnesses", () => {
  const generated = file("", "flags: [generated]").row;
  const asyncCall = file("", "flags: [generated, async]").row;
  const method = file("", "flags: [generated, async]\rincludes: [propertyHelper.js]").row;
  const map = file("", "flags: [noStrict]\rincludes: [propertyHelper.js]").row;
  route(generated, "argumentCalls");
  route(asyncCall, "asyncArgumentCalls");
  route(method, "asyncElements");
  route(method, "asyncClassAll");
  route(asyncCall, "asyncClassBare");
  route(map, "argumentMapProperties");
  for (const [input, profile] of [
    [asyncCall, "argumentCalls"], [generated, "asyncArgumentCalls"], [asyncCall, "asyncElements"],
    [asyncCall, "asyncClassAll"], [map, "asyncClassAll"], [method, "asyncClassBare"],
    [method, "asyncArgumentCalls"], [map, "asyncElements"], [map, "argumentMap"],
    [{ ...asyncCall, modes: ["strict"] }, "asyncArgumentCalls"],
    [{ ...generated, flags: [] }, "argumentCalls"],
    [{ ...method, harness: asyncCall.harness }, "asyncElements"],
  ]) assert.throws(() => route(input, profile));
});

test("fresh fields exclude hidden, inherited and intrinsic own properties", () => {
  const names = intrinsicInventory();
  for (const key of ["constructor", "map", "length", "stack", "lastIndex", "charAt", "getTime"]) {
    assert.ok(names.includes(key), key);
  }
  assert.equal(names.length, 154);
  assert.equal(compareIntrinsicNames(names.toReversed()), names.length);
  assert.throws(() => compareIntrinsicNames(names.filter(s => s !== "lastIndex")), /intrinsic/);
  assert.throws(() => compareIntrinsicNames([...names, "map"]), /intrinsic/);
});

test("free names must exclude globals, inherited methods, helper bindings and callbacks", () => {
  const harness = new Map([
    ["assert.js", "function assert() {}"], ["sta.js", "function UserError() {}"],
    ["compareArray.js", "var another;"], ["propertyHelper.js", "var fromPropertyHelper;"],
    ["promiseHelper.js", "function checkSequence() {}"], ["asyncHelpers.js", "function asyncTest() {}"],
    ["doneprintHandle.js", "Object.defineProperty(this,'foo',{value:1})"],
    ["deepEqual.js", "var deepHelper;"],
  ]);
  const names = realmInventory(harness);
  for (const key of ["constructor", "toString", "assert", "print", "another", "report",
    "foo", "Object", "Array", "Symbol", "asyncTest", "Error", "UserError", "TypeError", "checkSequence", "fromPropertyHelper", "deepHelper", "undefined", "__proto__"]) assert.ok(names.includes(key), key);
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

test("the caller extension requires the precise feature and sloppy mode", () => {
  const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
  const item = file(`
    function first() { return second(); }
    function second() { return arguments.callee.caller; }
    const caller = first();
    if (caller !== first && caller !== undefined) throw Error();
  `, "features: [caller]\rflags: [noStrict]");
  item.profile = "legacyCaller";
  assert.equal(observe(item, helpers), 1);
  for (const row of [
    file("", "flags: [noStrict]").row,
    file("", "features: [caller]").row,
    file("", "features: [caller]\rflags: [onlyStrict]").row,
    { ...item.row, modes: ["strict"] },
  ]) assert.throws(() => observe({ ...item, row }, helpers));
});

test("a global var shadows the inherited __proto__ accessor in both Script modes", () => {
  const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
  const item = file(`
    const before = Object.getPrototypeOf(globalThis);
    if (this !== globalThis || __proto__ !== undefined ||
        !Object.hasOwn(globalThis, "__proto__")) throw Error("script instantiation");
    var __proto__ = 17;
    const slot = Object.getOwnPropertyDescriptor(globalThis, "__proto__");
    if (!slot || slot.value !== 17 || slot.configurable || !slot.writable || !slot.enumerable) {
      throw new Error("global property");
    }
    const copy = {__proto__};
    if (Object.getPrototypeOf(globalThis) !== before ||
        __proto__ !== 17 || globalThis.__proto__ !== 17 ||
        !Object.hasOwn(copy, "__proto__") || copy.__proto__ !== 17) throw new Error("global binding");
  `);
  assert.equal(observe(item, helpers), 2);
  const fresh = file('if (Object.hasOwn(globalThis, "__proto__")) throw Error("leaked global");');
  assert.equal(observe(fresh, helpers), 2);
});

test("proxy trap profiles enforce the declared active realm in each script mode", () => {
  const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
  const local = file("if (typeof $262 !== 'undefined') throw Error('host leak');");
  const cross = file(`
    const remote = $262.createRealm().global;
    const callable = new remote.Function();
    const p = new Proxy(callable, { apply(t, receiver, args) {
      if (Object.getPrototypeOf(args) !== Array.prototype) throw Error("argument list");
    } });
    p(1, 2);
  `, "features: [cross-realm]");
  for (const [item, profile, wrong] of [[local, "proxyOrigin", "proxyOriginRealm"],
    [cross, "proxyOriginRealm", "proxyOrigin"]]) {
    item.profile = profile;
    assert.equal(observe(item, helpers), 2);
    assert.throws(() => observe({ ...item, profile: wrong }, helpers));
    assert.throws(() => route({ ...item.row, flags: ["onlyStrict"] }, profile));
  }
  assert.throws(() => observe({ ...cross, source: "" }, helpers));
});

test("symbol identity and registry sharing require one same-agent realm", () => {
  const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
  for (const [profile, body] of [
    ["symbolRealm", "if (other === Symbol || Symbol.iterator !== other.iterator) throw Error('identity')"],
    ["symbolRegistryRealm", "if (other.keyFor(Symbol.for('k')) !== 'k') throw Error('registry')"],
  ]) {
    const item = { ...file("var other = $262.createRealm().global.Symbol; " + body, "features: [cross-realm, Symbol]"), profile };
    route(item.row, profile);
    assert.equal(observe(item, helpers), 2);
    assert.throws(() => route(file("").row, profile));
    assert.throws(() => route(item.row, "symbolRegistry"));
    assert.throws(() => observe({ ...item, source: "" }, helpers));
    assert.throws(() => observe({ ...item, source: item.source + "; $262.createRealm();" }, helpers));
  }
});

test("locale and assignment profiles enforce the actual language modes", () => {
  const strict = file("", "flags: [onlyStrict]").row;
  const single = file("", "flags: [noStrict]").row;
  route(file("", "flags: [generated]").row, "compoundPrivate");
  assert.throws(() => route(file("").row, "compoundPrivate"));
  assert.throws(() => route(file("", "flags: [generated]\rincludes: [propertyHelper.js]").row, "compoundPrivate"));
  route(single, "updateEnv");
  assert.throws(() => route(single, "update"));
  assert.throws(() => route(strict, "updateEnv"));
  assert.throws(() => route(file("").row, "updateEnv"));
  route(strict,"assignmentReadonly");
  assert.throws(() => route(single,"assignmentReadonly"));
  assert.throws(() => route(file("").row,"assignmentReadonly"));
  for (const profile of ["assignmentGlobal", "assignmentSilent", "assignmentDeleted"]) {
    route(single, profile);
    assert.throws(() => route(strict, profile));
    assert.throws(() => route(file("").row, profile));
    assert.throws(() => route(file("", "flags: [noStrict]\rincludes: [propertyHelper.js]").row, profile));
  }
  for (const profile of ["assignmentVariable","assignmentProperty","assignmentDescriptor","stringReplace","stringSplit"]) {
    assert.throws(() => route(single,profile));
    assert.throws(() => route(strict,profile));
  }
  route(single, "compoundEnv");
  assert.throws(() => route(strict, "compoundEnv"));
  assert.throws(() => route(single, "compound"));
  assert.throws(() => route(file("").row, "compoundEnv"));
  route(strict, "compoundWrite");
  assert.throws(() => route(single, "compoundWrite"));
  assert.throws(() => route(file("").row, "compoundWrite"));
  route(strict, "compoundMissingStrict");
  assert.throws(() => route(strict, "compoundMissing"));
  assert.throws(() => route(single, "compoundMissingStrict"));
  route(strict, "objectLocaleStrict");
  assert.throws(() => route(strict, "objectLocale"));
  assert.throws(() => route(file("").row, "objectLocaleStrict"));
  assert.throws(() => route({ ...strict, modes: ["sloppy"] }, "objectLocaleStrict"));
});

test("a borrowed String method creates errors in its own realm", () => {
  const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
  const item = { ...file(`
    const f = $262.createRealm().global;
    let error;
    try { f.String.prototype.valueOf.call({}); } catch (e) { error = e; }
    if (error.constructor !== f.TypeError || error instanceof TypeError) throw Error("wrong realm");
  `, "features: [cross-realm]"), profile: "stringMethodRealm" };
  route(item.row, item.profile);
  assert.equal(observe(item, helpers), 2);
  assert.throws(() => route(file("").row, item.profile));
  assert.throws(() => route(item.row, "stringMethod"));
  assert.throws(() => observe({ ...item, source: "" }, helpers));
});

test("a BigInt wrapper uses one distinct realm and retains its own slot", () => {
  const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
  const item = { ...file(`
    const foreign = $262.createRealm().global;
    const x = foreign.Object(17n);
    if (foreign.BigInt === BigInt || Object.getPrototypeOf(x) !== foreign.BigInt.prototype ||
        BigInt.prototype.valueOf.call(x) !== 17n) throw Error("foreign wrapper");
  `, "features: [cross-realm]"), profile: "bigIntMethodRealm" };
  route(item.row, item.profile);
  assert.equal(observe(item, helpers), 2);
  assert.throws(() => route(file("").row, item.profile));
  assert.throws(() => route(item.row, "bigIntMethod"));
  assert.throws(() => observe({ ...item, source: "" }, helpers));
});

test("dynamic construction gets the exact declared number of fresh realms", () => {
  const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
  for (const n of [1, 2, 3, 4]) {
    const one = "seen.add($262.createRealm().global.Function);";
    const item = file("const seen = new Set([Function]);" + one.repeat(n) +
      "if (seen.size !== " + (n + 1) + ") throw Error('shared identity');", "features: [cross-realm]");
    item.profile = "functionOrigin" + n;
    assert.equal(observe(item, helpers), 2);
    assert.throws(() => route(file("").row, item.profile));
    assert.throws(() => observe({ ...item, source: "" }, helpers));
    assert.throws(() => observe({ ...item, source: item.source + one }, helpers));
  }
});

test("prototype fallback follows newTarget through bind and an empty proxy", () => {
  const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
  const item = file(`
    const r = $262.createRealm().global;
    const C = new r.Function();
    C.prototype = null;
    const X = new Proxy(Array.bind(null), {});
    const x = Reflect.construct(X, [], C);
    if (!Array.isArray(x) || Object.getPrototypeOf(x) !== r.Array.prototype) throw Error("fallback");
    C.prototype = {};
    if (Object.getPrototypeOf(Reflect.construct(X, [], C)) !== C.prototype) throw Error("identity");
  `, "features: [cross-realm]");
  item.profile = "protoRealm";
  assert.equal(observe(item, helpers), 2);
  assert.throws(() => route(file("").row, item.profile));
  assert.throws(() => route({ ...item.row, flags: ["onlyStrict"] }, item.profile));
  assert.throws(() => observe({ ...item, source: "" }, helpers));
  assert.throws(() => observe({ ...item, source: item.source + "$262.createRealm();" }, helpers));
});

test("cross-realm array species uses one foreign intrinsic and allocates locally", () => {
  const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
  const item = file(`
    const foreign = $262.createRealm().global;
    if ("$262" in foreign || foreign.Array === Array) throw Error("realm identity");
    const input = foreign.Array.of(1);
    const result = Array.prototype.map.call(input, x => x + 1);
    if (result[0] !== 2 || Object.getPrototypeOf(result) !== Array.prototype) throw Error("allocation");
  `, "features: [cross-realm]");
  item.profile = "arraySpeciesRealm";
  assert.equal(observe(item, helpers), 2);
  assert.throws(() => route(item.row, "arraySpecies"));
  assert.throws(() => route(file("").row, "arraySpeciesRealm"));
  assert.throws(() => observe({ ...item, source: "" }, helpers));
  assert.throws(() => observe({ ...item, source: item.source + "$262.createRealm();" }, helpers));
  assert.throws(() => observe({ ...item, profile: "arraySpecies" }, helpers));
});

test("cross-realm array edits require exactly one fresh realm", () => {
  const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
  const item = file(`
    const foreign = $262.createRealm().global;
    if ("$262" in foreign || foreign.Array === Array) throw Error("realm identity");
    const input = foreign.Array.of(1);
    const result = Array.prototype.slice.call(input);
    if (result[0] !== 1 || Object.getPrototypeOf(result) !== Array.prototype) throw Error("allocation");
  `, "features: [cross-realm]");
  item.profile = "arraySpeciesEditRealm";
  assert.equal(observe(item, helpers), 2);
  assert.throws(() => route(item.row, "arraySpeciesEdit"));
  assert.throws(() => route(file("").row, "arraySpeciesEditRealm"));
  assert.throws(() => observe({ ...item, source: "" }, helpers));
  assert.throws(() => observe({ ...item, source: item.source + "$262.createRealm();" }, helpers));
  assert.throws(() => observe({ ...item, profile: "arraySpeciesEdit" }, helpers));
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

test("queue and callback evidence belongs to the same source as the primary verdict", () => {
  const c = {...file(),profile:"asyncHead"};
  const names = ["Case13.proved","Case13.composed","Case13.queue","Case13.reactions"];
  const echo = "source " + JSON.stringify(source);
  const lines = keys => [...keys.map(n => "'" + n + "' depends on axioms: [propext]"),echo];
  const ok = receipts([c],[names],lines(names));
  assert.deepEqual(Object.keys(ok[0].audit),names);
  for (const [i, name] of names.entries()) {
    const renamed = name.replace("Case13.", "Case14.");
    for (const forged of [names.toReversed(), names.toSpliced(i, 1),
      names.with(i, renamed), names.with(i, names[(i + 1) % names.length])]) {
      assert.throws(() => receipts([c], [forged], lines(forged)));
      assert.throws(() => receipts([c], [names], lines(forged)));
    }
    const bad = lines(names);
    bad[i] = bad[i].replace("propext", "sorryAx");
    assert.throws(() => receipts([c], [names], bad));
  }
});

test("only exact Lean responses and source echoes pass the gate", () => {
  const names = ["Case0.proved", "Case0.composed"];
  const accept = lines => receipts([file()], [names], lines);
  const [ok, run] = names.map(name => "'" + name + "' depends on axioms: [propext]");
  const echo = "source " + JSON.stringify(source);
  assert.equal(accept([ok, run, echo]).length, 1);
  assert.throws(() => receipts([file()], [[names[0]]], [ok, echo]));
  for (const lines of [[ok, echo], [run, echo], [run, ok, echo], [ok, run], [ok, run, echo, echo],
    [ok, run, echo.replace("true", "false")]]) assert.throws(() => accept(lines));
  for (const change of [s => s.replace("Case0", "Case1"), s => s.replace("propext", "sorryAx"),
    s => s.replace("propext", "Classical.choice")]) {
    assert.throws(() => accept([change(ok), run, echo]));
    assert.throws(() => accept([ok, change(run), echo]));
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

test("only the registered RegExp program may store the realm-local print function", () => {
  const c = file("Array.print=print;","features: [Symbol.replace]");
  assert.throws(() => route(c.row,"regExpGlobalPrint"));
  assert.throws(() => route({...c.row,path:arrayPrintPath},"regExpGlobalPrint"));
  assert.throws(() => route({...c.row,path:arrayPrintPath},"regExpSubstitution"));
  const one = scriptContext(), two = scriptContext();
  const verify = arrayPrintHost(one), other = arrayPrintHost(two);
  assert.notEqual(one.print,two.print);
  assert.throws(verify);
  new Script("Array.print=print;").runInContext(one);
  verify();
  assert.throws(other);
  new Script("Array.print=print;print();").runInContext(two);
  assert.throws(other,/unexpected print call/);
  new Script("Array.print=function(){};").runInContext(one);
  assert.throws(verify);
  assert.ok(!("print" in scriptContext()));
});

test("Annex B setYear uses the relative year in both reentrant traces", () => {
  for (const path of legacyDatePaths) {
    const invalid = path.endsWith("-invalid.js");
    const ms = invalid ? -2177452800000 : -2177323200000;
    const replacement = invalid ? "NaN" : 129600000;
    const hour = invalid ? 0 : 12;
    const trace = {
      outcome:"hours value still intact Expected SameValue(«" + hour + "», «1») to be true",
      state:[1,ms,ms,1901,0,invalid ? 1 : 2,hour,0,0,0],
      events:[
        ["setHours","enter",true,0,null,[1,2,3,4]],["setHours","exit",3723004,3723004,null],
        ["setYear","enter",true,3723004,0,["value"]],["setTime","enter",true,3723004,1,[replacement]],
        ["setTime","exit",replacement,replacement,1],["setYear","exit",ms,ms,1],
      ],
    };
    checkDateTrace(path,trace);
    for (const state of [trace.state.with(3,1),trace.state.with(0,2),trace.state.with(6,1)])
      assert.throws(() => checkDateTrace(path,{...trace,state}));
    assert.throws(() => checkDateTrace(path,{...trace,events:trace.events.with(2,trace.events[2].with(0,"setFullYear"))}));
    assert.throws(() => checkDateTrace(datePaths[0],trace));
  }
});

test("a Date disagreement requires the receiver, nested call and complete post-state", () => {
  const path = datePaths.find(p => p.includes("setFullYear/") && p.endsWith("-invalid.js"));
  const clock = -62135596800000;
  const raw = {outcome:"hours value still intact Expected SameValue(«0», «1») to be true",
    state:[1,clock,clock,1,0,1,0,0,0,0],events:[
      ["setHours","enter",true,0,null,[1,2,3,4]],["setHours","exit",3723004,3723004,null],
      ["setFullYear","enter",true,3723004,0,["value"]],["setTime","enter",true,3723004,1,["NaN"]],
      ["setTime","exit","NaN","NaN",1],["setFullYear","exit",clock,clock,1],
    ]};
  checkDateTrace(path,raw);
  for (const p of datePaths.filter(p => p !== path)) assert.throws(() => checkDateTrace(p,raw));
  for (const change of [{outcome:"pass"},{events:raw.events.slice(1)},{state:raw.state.with(1,0)},
    {state:raw.state.with(5,2)},{state:raw.state.with(9,4)}]) {
    assert.throws(() => checkDateTrace(path,{...raw,...change}));
  }
  for (const [index,slot,bad] of [[0,2,false],[1,3,0],[2,5,["other"]],[3,4,2],[4,2,"-0"],[5,3,0]]) {
    const events = raw.events.with(index,raw.events[index].with(slot,bad));
    assert.throws(() => checkDateTrace(path,{...raw,events}));
  }
});

test("a subarray species can distinguish an absent argument from undefined", () => {
  const profile = regionProfile;
  const hashes = ["444688e8dbe61c98260e1b33c4d2aa252f5ac0394fa02ed16a5cb41247c60c5b",
    "8c6e8c658584a6b3db6b288d2c51c494043bd2dd2b638f22e2a23ffb0cdb78ac"];
  const includes = ["compareArray.js","testTypedArray.js"];
  const files = new Map(regionPaths.map((path,i) => [path,{...row,path,sha256:hashes[i],
    flags:[],modes:["sloppy","strict"],includes,features:[...(i ? [] : ["BigInt"]),"Symbol.species","TypedArray"],
    harness:["assert.js","sta.js",...includes]}]));
  const inventory = {...corpus,files,read:() => ""};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",files:regionPaths};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const records = disagreements(inventory,[],manifest);
  assert.equal(records.length,2);
  const [first] = records;
  for (const change of [{flags:["onlyStrict"]},{modes:["sloppy"]},{features:[]},{harness:[]},
    {includes:includes.toReversed()},{sha256:hashes[1]}])
    assert.throws(() => validateRegionArgs({...first.row,...change},profile));
  for (const change of [{message:"other"},{observed:"TypeError"},{files:regionPaths.slice(0,1)}])
    assert.throws(() => disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  assert.throws(() => disagreements(inventory,[first],manifest));
  assert.throws(() => observeDisagreement(first,new Map()),/subarray/);
  const proofs = records.map(({row}) => ({...proof,path:row.path,profile,sha256:row.sha256,modes:row.modes}));
  assert.throws(() => coverage(inventory,proofs),/unexpected credit/);
  const {summary,rows} = coverage(inventory,[],proofs);
  assert.deepEqual(summary.divergences,{files:2,variants:4});
  assert.equal(summary.totals.proved,0);
  assert.equal(differences(summary,rows).match(/buffer, offset, undefined/g).length,2);
});

test("Collator keyword overrides require the second runtime and exclude attributes", () => {
  const profile = "intlCollatorKeysCo";
  const item = {...row,path:collatorResolutionPath,phase:"positive",type:null,section:"intl402",flags:[],
    modes:["sloppy","strict"],features:[],includes:[],harness:["assert.js","sta.js"],
    sha256:"90285ec092e99fa17c3c81762c595281ca07de286c47ba3e012a57ffb3e1e165"};
  const inventory = {...corpus,files:new Map([[item.path,item]]),read:()=>""};
  route(item,profile);
  assert.equal(ordinaryScript({row:item,profile}),false);
  assert.equal(ordinaryScript({row:{...item,path:"other"},profile:"intlCollatorKeys"}),false);
  assert.equal(ordinaryScript({row:{...item,path:"test/intl402/Collator/unicode-ext-seq-with-attribute.js"},profile:"intlCollatorKeysTag"}),true);
  for (const patch of [{path:item.path+"x"},{modes:["strict"]},{sha256:"1".repeat(64)},{features:["Intl.Locale"]},{includes:["testIntl.js"]}])
    assert.throws(()=>route({...item,...patch},profile));
  const receipt = {...proof,path:item.path,sha256:item.sha256,modes:item.modes,profile};
  const {summary} = coverage(inventory,[receipt]);
  assert.deepEqual(summary.collatorResolution,{node:"v26.15.1",files:1,observations:2});
  assert.deepEqual(summary.collatorKeys,{files:1,variants:2});
});

test("only the pinned locale reduction uses the second runtime", () => {
  const profile = "intlLocaleLikely";
  const item = {...row,path:localeMinimizePath,phase:"positive",type:null,section:"intl402",flags:[],
    modes:["sloppy","strict"],features:["Intl.Locale"],includes:[],harness:["assert.js","sta.js"],
    sha256:"f975ba847107f6564e1bc376c1622671998174afe07c160aec7ec04ce3d11e06"};
  const inventory = {...corpus,files:new Map([[item.path,item]]),read:()=>""};
  route(item,profile);
  assert.equal(ordinaryScript({row:item,profile}),false);
  assert.equal(ordinaryScript({row:{...item,path:"test/intl402/Locale/likely-subtags.js"},profile}),true);
  for (const patch of [{path:item.path+"x"},{modes:["strict"]},{sha256:"1".repeat(64)},{features:[]}])
    assert.throws(()=>route({...item,...patch},profile));
  const receipt = {...proof,path:item.path,sha256:item.sha256,modes:item.modes,profile};
  const {summary} = coverage(inventory,[receipt]);
  assert.deepEqual(summary.localeMinimize,{node:"v26.15.1",files:1,observations:2});
  assert.deepEqual(summary.localeLikely,{files:1,variants:2});
});

test("the complete case plane requires a source echo and the Unicode 17 runtime", () => {
  const profile = "stringCasePlane";
  const item = {...row,path:casePlanePath,phase:"positive",type:null,section:"staging",flags:[],
    modes:["sloppy","strict"],features:[],includes:[],harness:["assert.js","sta.js"],
    sha256:"9a4ddd91a0916bb7b02d96ae8368bf51047b835b8eb04a192f3714b598945ede"};
  const inventory = {...corpus,files:new Map([[item.path,item]]),read:()=>""};
  route(item,profile);
  assert.equal(ordinaryScript({row:item,profile}),false);
  for (const patch of [{path:item.path+"x"},{modes:["strict"]},{sha256:"1".repeat(64)},{includes:["testIntl.js"]}])
    assert.throws(()=>route({...item,...patch},profile));
  const receipt = {...proof,path:item.path,sha256:item.sha256,modes:item.modes,profile};
  assert.deepEqual(coverage(inventory,[receipt]).summary.casePlane,
    {node:"v26.15.1",files:1,observations:2});
  assert.throws(()=>coverage(inventory,[{...receipt,profile:"stringCasePoint"}]));
  const sent = "x".repeat(4 * 1024 * 1024) + "a";
  const accept = body => receipts([{row:item,source:sent,profile}],[["Case0.proved"]],
    ["'Case0.proved' depends on axioms: [propext]","source " + JSON.stringify(body)]);
  assert.equal(accept(sent).length,1);
  assert.throws(()=>accept(sent.slice(0,-1)+"b"),/Lean source mismatch/);
});

test("emoji property coverage pins the edition, harness and Script modes", () => {
  for (const [version,profile,other] of [["17.0","emojiSetsNew","emojiSets"],["16.0","emojiSets","emojiSetsNew"]]) {
    const item = {...row,path:"test/built-ins/RegExp/unicodeSets/generated/rgi-emoji-"+version+".js",
      phase:"positive",type:null,flags:[],section:"built-ins",features:["regexp-unicode-property-escapes","regexp-v-flag"],
      modes:["sloppy","strict"],includes:["regExpUtils.js"],harness:["assert.js","sta.js","regExpUtils.js"]};
    const inventory = {...corpus,files:new Map([[item.path,item]]),read:()=>""};
    assert.equal(emojiProfile(item.path),profile);
    route(item,profile);
    assert.throws(()=>route(item,other));
    for (const change of [{features:[]},{modes:["sloppy"]},{includes:[]},{harness:[]}])
      assert.throws(()=>route({...item,...change},profile));
    const receipt = {...proof,path:item.path,sha256:item.sha256,modes:item.modes,profile};
    assert.throws(()=>coverage(inventory,[{...receipt,profile:other}]));
    const n = version === "17.0" ? 1 : 0;
    assert.deepEqual(coverage(inventory,[receipt]).summary.emoji17,
      {node:"v26.15.1",files:n,observations:2*n});
  }
});

test("the fallback symbol must differ between realms for ordinary coverage", () => {
  const profile = "intlFallbackRealm";
  const item = {...row,path:fallbackRealm,sha256:"2d62190c82c9daf3b6b13de507afad0d661e23cbf044f25bedac38eaf9e505da",
    phase:"positive",type:null,flags:[],section:"intl402",features:["intl-normative-optional"],
    modes:["sloppy","strict"],includes:[],harness:["assert.js","sta.js"]};
  const inventory = {...corpus,files:new Map([[item.path,item]]),read:()=>""};
  route(item,profile);
  for (const change of [{features:[]},{modes:["strict"]},{includes:["propertyHelper.js"]},
    {harness:[]},{sha256:"0".repeat(64)}]) assert.throws(()=>route({...item,...change},profile));
  assert.throws(()=>intlFallbackMetadata(item,"intlFallback"));
  const receipt = {...proof,path:item.path,sha256:item.sha256,modes:item.modes,profile};
  assert.throws(()=>coverage(inventory,[receipt]),/unexpected fallback symbol credit/);
  const {summary,rows} = coverage(inventory,[],[receipt]);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
  assert.equal(summary.totals.proved,0);
  assert.equal(differences(summary,rows).split(item.path).length,2);
});

test("a repeated month has a dedicated disagreement receipt", () => {
  const profile = "temporalRejectText";
  const item = {...row,path:repeatedMonth,sha256:"cb4615d0d4a46eb34526d3e6941123a7e61c0812710cc5ec0e8b0c4ac79c97ac",
    phase:"positive",type:null,flags:[],section:"built-ins",features:["Temporal"],
    modes:["sloppy","strict"],includes:[],harness:["assert.js","sta.js"]};
  const inventory = {...corpus,files:new Map([[item.path,item]]),read:()=>""};
  route(item,profile);
  validateRepeatedMonth(item,profile);
  for (const change of [{features:[]},{modes:["strict"]},{includes:["temporalHelpers.js"]},
    {harness:[]},{sha256:"0".repeat(64)}]) assert.throws(()=>route({...item,...change},profile));
  assert.throws(()=>validateRepeatedMonth(item,"temporalRejectStrings"));
  assert.throws(()=>observeTemporal([{row:item,profile,source:""}],new Map()));
  const receipt = {...proof,path:item.path,sha256:item.sha256,modes:item.modes,profile};
  assert.throws(()=>coverage(inventory,[receipt]),/unexpected repeated month credit/);
  const {summary,rows} = coverage(inventory,[],[receipt]);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
  assert.equal(summary.totals.proved + summary.temporal.files,0);
  assert.equal(differences(summary,rows).split(item.path).length,2);
});

test("numeric-leading time-zone components cannot earn ordinary Temporal credit", () => {
  const profile = "temporalRejectStrings";
  const item = {...row,path:"test/built-ins/Temporal/Instant/from/argument-string-invalid.js",sha256:"f818454794add2da727515d9d4ea01b2716f369c558d0d7afc7d169802999eaf",
    phase:"positive",type:null,flags:[],section:"built-ins",features:["Temporal","arrow-function"],
    modes:["sloppy","strict"],includes:[],harness:["assert.js","sta.js"]};
  const inventory = {...corpus,files:new Map([[item.path,item]]),read:()=>""};
  assert.equal(zoneConflict(item.path),true);
  assert.equal(zoneConflictFiles(profile).length,4);
  assert.equal(zoneConflictFiles("temporalRejectHelper").length,6);
  route(item,profile);
  validateZoneConflict(item,profile);
  for (const change of [{features:["Temporal"]},{modes:["sloppy"]},{includes:["temporalHelpers.js"]},
    {harness:[]},{sha256:"0".repeat(64)}]) assert.throws(()=>route({...item,...change},profile));
  assert.throws(()=>validateZoneConflict(item,"temporalRejectHelper"));
  assert.throws(()=>observeTemporal([{row:item,profile,source:""}],new Map()));
  const receipt = {...proof,path:item.path,sha256:item.sha256,modes:item.modes,profile};
  assert.throws(()=>coverage(inventory,[receipt]),/unexpected zone syntax credit/);
  const {summary,rows} = coverage(inventory,[],[receipt]);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
  assert.equal(summary.totals.proved + summary.temporal.files,0);
  assert.equal(differences(summary,rows).split(item.path).length,2);
});

test("time disambiguation proofs cannot enter ordinary Temporal credit", () => {
  const profile = "temporalTimeDesignatorHelper";
  const item = {...row,path:"test/built-ins/Temporal/PlainDate/prototype/toPlainDateTime/argument-string-time-designator-required-for-disambiguation.js",
    sha256:"5834fbf6a90d858617ee7c64c30aef43936a6afb4377df465d2efcaea9ff5d21",phase:"positive",type:null,flags:[],section:"built-ins",
    features:["Temporal","arrow-function"],modes:["sloppy","strict"],includes:["temporalHelpers.js"],
    harness:["assert.js","sta.js","temporalHelpers.js"]};
  const inventory = {...corpus,files:new Map([[item.path,item]]),read:()=>""};
  assert.equal(timeConflict(item.path),true);
  route(item,profile);
  validateTimeConflict(item,profile);
  for (const change of [{features:[]},{modes:["sloppy"]},{includes:[]},{harness:[]},{sha256:"0".repeat(64)}])
    assert.throws(()=>route({...item,...change},profile));
  assert.throws(()=>observeTemporal([{row:item,profile,source:""}],new Map()));
  const receipt = {...proof,path:item.path,sha256:item.sha256,modes:item.modes,profile};
  assert.throws(()=>coverage(inventory,[receipt]),/unexpected ambiguous time credit/);
  const {summary,rows} = coverage(inventory,[],[receipt]);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
  assert.equal(summary.totals.proved + summary.temporal.files,0);
  assert.equal(differences(summary,rows).split(item.path).length,2);
});

test("field order disagreements keep the exact realm, sources and both Script modes", () => {
  const profile = "temporalISOResolution";
  const digests = new Map([
    ["test/built-ins/Temporal/PlainDateTime/from/calendarresolvefields-error-ordering.js","151eb34e1ea5e305ab7d4517fd79a6dc5bf0175d20afa6fb3bd011c4690008b8"],
    ["test/built-ins/Temporal/PlainYearMonth/from/calendarresolvefields-error-ordering.js","cf84201ad0f88da4488d0294e13acf8d720cd6c7b7595c69de87ba34db9cf2e6"],
    ["test/built-ins/Temporal/ZonedDateTime/from/calendarresolvefields-error-ordering.js","961acea90953f254226c4c7cff23e4ab57b29ccd6d2abbd8f4a1400ba7bd5589"],
  ]);
  const files = new Map([...digests].map(([path,sha256])=>[path,{...row,path,sha256,section:"built-ins",
    phase:"positive",type:null,flags:[],features:["Temporal"],
    modes:["sloppy","strict"],includes:[],harness:["assert.js","sta.js"]}]));
  const inventory = {...corpus,files,read:()=>""};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",
    message:isoFailure,files:[...files.keys()]};
  assert.deepEqual(isoFiles,group.files);
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const disputed = disagreements(inventory,[],manifest);
  assert.equal(disputed.length,3);
  const {row:item} = disputed[0];
  for (const change of [{features:[]},{modes:["strict"]},{sha256:"a".repeat(64)}])
    assert.throws(()=>route({...item,...change},profile));
  for (const change of [{files:isoFiles.slice(1)},{message:"failure"},{observed:"TypeError"}])
    assert.throws(()=>disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  assert.throws(()=>disagreements(inventory,disputed,manifest));
  assert.throws(()=>observeTemporal(disputed,new Map()));
  const receipts = disputed.map(({row:r})=>({...proof,path:r.path,sha256:r.sha256,modes:r.modes,profile}));
  assert.throws(()=>coverage(inventory,receipts),/unexpected field order credit/);
  const {summary,rows} = coverage(inventory,[],receipts);
  assert.deepEqual(summary.divergences,{files:3,variants:6});
  assert.equal(summary.totals.proved + summary.temporal.files,0);
  const report = differences(summary,rows);
  for (const path of isoFiles) assert.equal(report.split(path).length,2);
});

test("uninitialized derived this retains the observed foreign error constructor", () => {
  const profile = "functionClassThrowRealm";
  const digests = new Map([
    ["test/built-ins/Function/internals/Construct/derived-this-uninitialized-realm.js","297dc701fdcb604fba0f218863528f7ea7ecbf04fbbf7e90cf9ed8d5d52de1d8"],
  ]);
  const files = new Map([...digests].map(([path,sha256])=>[path,{...row,path,sha256,section:"built-ins",
    phase:"positive",type:null,flags:[],features:["cross-realm","class"],
    modes:["sloppy","strict"],includes:[],harness:["assert.js","sta.js"]}]));
  const inventory = {...corpus,files,read:()=>""};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",
    message:derivedFailure,files:[...files.keys()]};
  assert.deepEqual(derivedFiles,group.files);
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const disputed = disagreements(inventory,[],manifest);
  assert.equal(disputed.length,1);
  const {row:item} = disputed[0];
  for (const change of [{features:[]},{modes:["strict"]},{sha256:"a".repeat(64)}])
    assert.throws(()=>route({...item,...change},profile));
  for (const change of [{files:derivedFiles.slice(1)},{message:"failure"},{observed:"TypeError"}])
    assert.throws(()=>disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  assert.throws(()=>disagreements(inventory,disputed,manifest));
  const receipts = disputed.map(({row:r})=>({...proof,path:r.path,sha256:r.sha256,modes:r.modes,profile}));
  assert.throws(()=>coverage(inventory,receipts),/unexpected derived class credit/);
  const {summary,rows} = coverage(inventory,[],receipts);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
  assert.equal(summary.totals.proved + summary.temporal.files,0);
  const report = differences(summary,rows);
  for (const path of derivedFiles) assert.equal(report.split(path).length,2);
});

test("case conversion ignores a later invalid locale in both Script modes", () => {
  const profile = "intlCaseList";
  const digests = new Map([
  ["test/intl402/String/prototype/toLocaleLowerCase/validates-all-locale-identifiers.js","4fb31d201ba0f96e36ef40708119cd799553fde75254400362469826da4d1f47"],
  ["test/intl402/String/prototype/toLocaleUpperCase/validates-all-locale-identifiers.js","e23a4578079f1d5dda32110f446952441f671ba62c6076191cf64a9d5db67631"]
]);
  const files = new Map([...digests].map(([path,sha256])=>[path,{...row,path,sha256,section:"intl402",
    phase:"positive",type:null,flags:[],features:[],
    modes:["sloppy","strict"],includes:[],harness:["assert.js","sta.js"]}]));
  const inventory = {...corpus,files,read:()=>""};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",
    files:[...files.keys()]};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const disputed = disagreements(inventory,[],manifest);
  assert.equal(disputed.length,2);
  const {row:item} = disputed[0];
  for (const change of [{features:["Temporal"]},{modes:["strict"]},{sha256:"a".repeat(64)}])
    assert.throws(()=>route({...item,...change},profile));
  for (const change of [{files:group.files.slice(1)},{message:"failure"},{observed:"TypeError"}])
    assert.throws(()=>disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  assert.throws(()=>disagreements(inventory,disputed,manifest));
  const receipts = disputed.map(({row:r})=>({...proof,path:r.path,sha256:r.sha256,modes:r.modes,profile}));
  assert.throws(()=>coverage(inventory,receipts));
  const {summary,rows} = coverage(inventory,[],receipts);
  assert.deepEqual(summary.divergences,{files:2,variants:4});
  assert.equal(summary.totals.proved,0);
  const report = differences(summary,rows);
  for (const path of group.files) assert.equal(report.split(path).length,2);
  const results = localeListSample();
  assert.equal(results.length,4);
  for (const {method,input,result,reads} of results) {
    assert.deepEqual(reads,["get length","has 0","get 0"]);
    assert.equal(result,method === "toLocaleLowerCase" ? input.toLowerCase() : input.toUpperCase());
  }
});

test("the missing era year remains a disagreement under both Script modes", () => {
  const profile = "temporalEraValidation";
  const digests = new Map([
    ["test/intl402/Temporal/PlainDate/from/calendar-invalid-era-empty-string.js","24b0b9333ec7f543cd013bc1faf52dea5851d0a4dd4491a9f8d5c790c57ca85b"],
    ["test/intl402/Temporal/PlainDateTime/from/calendar-invalid-era-empty-string.js","98397eac65d3540f9526686e8a96779e6aefd319504e4b6dca788fb0dca8647c"],
    ["test/intl402/Temporal/PlainMonthDay/from/calendar-invalid-era-empty-string.js","a9fec2c952208e6ded6cbc69992af4a66d8cc7682beaf0d249f365afecc1f74e"],
    ["test/intl402/Temporal/PlainYearMonth/from/calendar-invalid-era-empty-string.js","0d98d54e48894d98b86969e8e31980b8dfe7162724f18a68566d5190fb52f9ec"],
    ["test/intl402/Temporal/ZonedDateTime/from/calendar-invalid-era-empty-string.js","b7e669024d085d6f236f79254fa396a3944cbd3429c3223f3eb8bf98ea490f07"],
  ]);
  const files = new Map([...digests].map(([path,sha256])=>[path,{...row,path,sha256,section:"intl402",
    phase:"positive",type:null,flags:[],features:["Temporal","Intl.Era-monthcode"],
    modes:["sloppy","strict"],includes:[],harness:["assert.js","sta.js"]}]));
  const inventory = {...corpus,files,read:()=>""};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",
    message:emptyEraFailure,files:[...files.keys()]};
  assert.deepEqual(emptyEraFiles,group.files);
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const disputed = disagreements(inventory,[],manifest);
  assert.equal(disputed.length,5);
  const {row:item} = disputed[0];
  for (const change of [{features:["Temporal"]},{modes:["strict"]},{sha256:"a".repeat(64)}])
    assert.throws(()=>route({...item,...change},profile));
  for (const change of [{files:emptyEraFiles.slice(1)},{message:"failure"},{observed:"TypeError"}])
    assert.throws(()=>disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  assert.throws(()=>disagreements(inventory,disputed,manifest));
  assert.throws(()=>observeTemporal(disputed,new Map()));
  const receipts = disputed.map(({row:r})=>({...proof,path:r.path,sha256:r.sha256,modes:r.modes,profile}));
  assert.throws(()=>coverage(inventory,receipts),/unexpected empty era credit/);
  const {summary,rows} = coverage(inventory,[],receipts);
  assert.deepEqual(summary.divergences,{files:5,variants:10});
  assert.equal(summary.totals.proved + summary.temporal.files,0);
  const report = differences(summary,rows);
  for (const path of emptyEraFiles) assert.equal(report.split(path).length,2);
});

test("a successful calendar annotation cannot receive credit for the rejecting bag", () => {
  const profile = "temporalCalendarFallback";
  const digests = new Map([
    ["test/intl402/Temporal/PlainDate/from/islamic.js","963e01addf59301fb805eecc3c23608f9b460bf9bb8908fa36db9e99835efaa6"],
    ["test/intl402/Temporal/PlainDateTime/from/islamic.js","57f0857eb36ab5e20579679d59c1b65cf9795aed1c1bf7543f7d749e78327306"],
    ["test/intl402/Temporal/PlainMonthDay/from/islamic.js","97567e02b48647eabb4345827c5569558b9d4c9cc6fba62dcb9da09782d67007"],
    ["test/intl402/Temporal/PlainYearMonth/from/islamic.js","3bea8ece2d4d01d7dd2c3b79046a4c0239179a9427241856ee657d53912d48e2"],
    ["test/intl402/Temporal/ZonedDateTime/from/islamic.js","378390b97021a13eba315e91f28e684a90ec956a7e4a65157ea8a337be4d1a27"],
  ]);
  const files = new Map([...digests].map(([path,sha256])=>[path,{...row,path,sha256,section:"intl402",
    phase:"positive",type:null,flags:[],features:["Temporal","Intl.Era-monthcode"],
    modes:["sloppy","strict"],includes:[],harness:["assert.js","sta.js"]}]));
  const inventory = {...corpus,files,read:()=>""};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",
    message:fallbackFailure,files:[...files.keys()]};
  assert.deepEqual(fallbackFiles,group.files);
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const disputed = disagreements(inventory,[],manifest);
  assert.equal(disputed.length,5);
  const {row:item} = disputed[0];
  for (const change of [{features:["Temporal"]},{modes:["strict"]},{sha256:"a".repeat(64)}])
    assert.throws(()=>route({...item,...change},profile));
  for (const change of [{files:fallbackFiles.slice(1)},{message:"failure"},{observed:"TypeError"}])
    assert.throws(()=>disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  assert.throws(()=>disagreements(inventory,disputed,manifest));
  assert.throws(()=>observeTemporal(disputed,new Map()));
  const receipts = disputed.map(({row:r})=>({...proof,path:r.path,sha256:r.sha256,modes:r.modes,profile}));
  assert.throws(()=>coverage(inventory,receipts),/unexpected calendar fallback credit/);
  const {summary,rows} = coverage(inventory,[],receipts);
  assert.deepEqual(summary.divergences,{files:5,variants:10});
  assert.equal(summary.totals.proved + summary.temporal.files,0);
  const report = differences(summary,rows);
  for (const path of fallbackFiles) assert.equal(report.split(path).length,2);
});

test("a wide Temporal day count needs the pinned failure and stays outside credit", () => {
  const profile = "temporalDurationLimit";
  const item = {...row,path:wideDuration,phase:"positive",type:null,flags:[],section:"built-ins",
    features:["Temporal"],modes:["sloppy","strict"],includes:[],
    harness:["assert.js","sta.js"],
    sha256:"2b10590738cfa4862ae8bae10ab7efdd7a160a797d0a87c5f2802661e5463f96"};
  const inventory = {...corpus,files:new Map([[item.path,item]]),read:()=>""};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",
    message:wideFailure,files:[item.path]};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const [disputed] = disagreements(inventory,[],manifest);
  assert.equal(disputed.row,item);
  for (const change of [{features:[]},{harness:[]},{modes:["strict"]},{flags:["module"]},{sha256:"a".repeat(64)}])
    assert.throws(()=>route({...item,...change},profile));
  for (const change of [{files:[]},{message:"failure"},{observed:"TypeError"},{expected:"TypeError"}])
    assert.throws(()=>disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  assert.throws(()=>disagreements(inventory,[disputed],manifest));
  assert.throws(()=>observeTemporal([disputed],new Map()));
  const receipt = {...proof,path:item.path,sha256:item.sha256,modes:item.modes,profile};
  assert.throws(()=>coverage(inventory,[receipt]),/unexpected large duration credit/);
  const {summary,rows} = coverage(inventory,[],[receipt]);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
  assert.equal(summary.totals.proved + summary.temporal.files,0);
  assert.equal(differences(summary,rows).split(item.path).length,2);
});

test("one explicit undefined leaves async iterator disposal arity outside credit", () => {
  const profile = "asyncDisposeReturn";
  const item = {...row,path:disposeDifference,phase:"positive",type:null,flags:["async"],
    features:["explicit-resource-management"],modes:["sloppy","strict"],includes:["asyncHelpers.js"],
    harness:["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],
    sha256:"e377810769a55f19f5629c0f641bf7b145936a32460eadd76807ac1c58619bfb"};
  const inventory = {...corpus,files:new Map([[item.path,item]]),read:()=>""};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",
    message:disposeFailure,files:[item.path]};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const [disputed] = disagreements(inventory,[],manifest);
  assert.equal(disputed.row,item);
  for (const change of [{includes:[]},{harness:[]},{modes:["strict"]},{flags:[]},{sha256:"a".repeat(64)}])
    assert.throws(()=>route({...item,...change},profile));
  for (const change of [{files:[]},{message:"failure"},{observed:"TypeError"},{expected:"TypeError"}])
    assert.throws(()=>disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  assert.throws(()=>disagreements(inventory,[disputed],manifest));
  assert.throws(()=>observeDisagreement(disputed,new Map()));
  const receipt = {...proof,path:item.path,sha256:item.sha256,modes:item.modes,profile};
  assert.throws(()=>coverage(inventory,[receipt]),/unexpected credit/);
  const {summary,rows} = coverage(inventory,[],[receipt]);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
  assert.equal(summary.totals.proved,0);
  assert.match(differences(summary,rows),/Async iterator disposal/);
});

test("a direct eval scope mismatch requires the exact spread argument and both modes", () => {
  const profile = "evalSpread";
  const spread = {...row,path:evalSpreadPath,phase:"positive",type:null,flags:[],features:["Symbol.iterator"],
    modes:["sloppy","strict"],includes:[],harness:["assert.js","sta.js"],
    sha256:"00323d72969c804b8093dbe36a8772af23c57d881ca9621f639edf15849af028"};
  const files = new Map([[spread.path,spread]]);
  const inventory = {...corpus,files,read:()=>""};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",files:[spread.path]};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const [item] = disagreements(inventory,[],manifest);
  assert.equal(item.row,spread);
  for (const change of [{flags:["onlyStrict"]},{modes:["strict"]},{features:[]},{harness:[]},
    {path:"test/language/expressions/call/eval-spread-empty.js"},{sha256:"0".repeat(64)}])
    assert.throws(()=>validateEvalSpread({...spread,...change},profile));
  assert.throws(()=>route(spread,"evalArguments"));
  assert.throws(()=>disagreements(inventory,[item],manifest));
  assert.throws(()=>observeDisagreement(item,new Map()));
  const receipt = {...proof,path:spread.path,sha256:spread.sha256,modes:spread.modes,profile};
  assert.throws(()=>coverage(inventory,[receipt]),/unexpected credit/);
  const {summary,rows} = coverage(inventory,[],[receipt]);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
  assert.equal(summary.totals.proved,0);
  assert.match(differences(summary,rows),/Direct eval with a final spread/);
});

test("strict tail positions require the pinned helper, source and feature flags", () => {
  const profile = "tailPositionStrict";
  const paths = tailPositionPaths(profile);
  assert.equal(paths.length,26);
  assert.equal(new Set(paths).size,26);
  const path = "test/language/expressions/coalesce/tco-pos-null.js";
  const item = {...row,path,sha256:"ec25ce2e585ccff5748b586fd0cb859676af661166df79f49f083b75ab381488",
    flags:["onlyStrict"],modes:["strict"],includes:["tcoHelper.js"],
    features:["tail-call-optimization","coalesce-expression"],harness:["assert.js","sta.js","tcoHelper.js"]};
  validateTailPosition(item,profile);
  for (const change of [{flags:[]},{modes:["sloppy"]},{harness:[]},{includes:[]},
    {sha256:"0".repeat(64)},{features:["tail-call-optimization"]}]) {
    assert.throws(() => validateTailPosition({...item,...change},profile));
  }
  assert.throws(() => validateTailPosition(item,"callTailStrict"));
  const inventory = {...corpus,files:new Map([[path,item]])};
  const entry = {...proof,path,profile,sha256:item.sha256,modes:item.modes};
  assert.throws(() => coverage(inventory,[entry]),/unexpected credit/);
  const {summary,rows} = coverage(inventory,[],[entry]);
  assert.equal(summary.totals.proved,0);
  assert.deepEqual(summary.divergences,{files:1,variants:1});
  const report = differences(summary,rows);
  assert.match(report,/Maximum call stack size exceeded/);
  assert.equal(report.split(path + ")").length,2);
});

test("ordinary tail calls keep the strict and sloppy disagreements separate", () => {
  const groups = ["callTailStrict","callTailSloppy"].map(profile => ({
    profile,phase:"positive",expected:null,observed:"stack-limit",
    message:"Maximum call stack size exceeded",files:callTailPaths(profile),
  }));
  assert.deepEqual(groups.map(g => g.files.length),[2,4]);
  const hashes = [
    "a04125ba26381cfe00cdd5cccb4c0b511267742629d19e2dc4c75efbc4deba1c",
    "f5c5906b1c713cdd22560c7872438fe2c7119011d6a96cf47675ce1ca26a92e0",
    "8d381595908fa414b6aaa027f3386bf922220738e1902b16037f08f836b1c803",
    "d87d82ebfe86486a7b96a1fec941feb15f6a106ee21014576d1c8e5829c66e4c",
    "f94189f89e34ede682bb5745abb28cb8dd75b60e1d5011037bfbc49b737d1cce",
    "d50ebf30dfa315ea5ba57fe555176a0ecbd393fe4515fcaf7ae52e8f256eebec",
  ];
  const files = new Map(groups.flatMap(g => g.files).map((path,i) => [path,{
    ...row,path,sha256:hashes[i],flags:[i < 2 ? "onlyStrict" : "noStrict"],
    modes:[i < 2 ? "strict" : "sloppy"],includes:["tcoHelper.js"],features:["tail-call-optimization"],
    harness:["assert.js","sta.js","tcoHelper.js"],
  }]));
  const inventory = {...corpus,files,read:() => ""};
  const manifest = {revision:pin.revision,node:process.version,groups};
  const records = disagreements(inventory,[],manifest);
  assert.equal(records.length,6);
  for (const entry of records) {
    const {row:r,profile} = entry;
    for (const change of [{flags:[]},{modes:[]},{includes:[]},{features:[]},{harness:[]},{sha256:"0".repeat(64)}])
      assert.throws(() => validateCallTail({...r,...change},profile));
    assert.throws(() => route(r,templateTailProfile));
    assert.throws(() => validateCallTail(r,profile === "callTailStrict" ? "callTailSloppy" : "callTailStrict"));
    assert.throws(() => observeDisagreement(entry,new Map()));
  }
  for (const group of groups) {
    for (const change of [{message:"other"},{observed:"RangeError"},{files:group.files.slice(1)}])
      assert.throws(() => disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  }
  assert.throws(() => disagreements(inventory,[records[0]],manifest));
  const proofs = records.map(({row,profile}) => ({...proof,path:row.path,profile,sha256:row.sha256,modes:row.modes}));
  assert.throws(() => coverage(inventory,proofs),/unexpected credit/);
  const {summary,rows} = coverage(inventory,[],proofs);
  assert.deepEqual(summary.divergences,{files:6,variants:6});
  assert.equal(summary.totals.proved,0);
  const report = differences(summary,rows);
  assert.equal(report.match(/Maximum call stack size exceeded/g).length,6);
  for (const {row} of records) assert.equal(report.split(row.path + ")").length,2);
});

test("a stack limit is distinct from a proven strict tail call", () => {
  const profile = templateTailProfile;
  const hashes = ["43bf6ad98c060a309bbd630e6bb64ff1d07a211513f7e606b7384612380ddf5c",
    "2eb3b051c3cd031040fd7c5d3915601daaefa8e2e779276c04af65b506a655f0"];
  const files = new Map(tailPaths.map((path,i) => [path,{...row,path,sha256:hashes[i],
    flags:["onlyStrict"],modes:["strict"],includes:["tcoHelper.js"],features:["tail-call-optimization"],
    harness:["assert.js","sta.js","tcoHelper.js"]}]));
  const inventory = {...corpus,files,read:() => ""};
  const group = {profile,phase:"positive",expected:null,observed:"stack-limit",
    message:"Maximum call stack size exceeded",files:tailPaths};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const records = disagreements(inventory,[],manifest);
  assert.equal(records.length,2);
  const [first] = records;
  for (const change of [{flags:[]},{modes:["sloppy"]},{features:[]},{harness:[]},{includes:[]},{sha256:hashes[1]}])
    assert.throws(() => validateTemplateTail({...first.row,...change},profile));
  for (const change of [{message:"other"},{observed:"RangeError"},{files:tailPaths.slice(0,1)}])
    assert.throws(() => disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  assert.throws(() => disagreements(inventory,[first],manifest));
  assert.throws(() => stageTailHelper({dir:"unused",harness:new Map([["tcoHelper.js","var $MAX_ITERATIONS = 1;"]])}),
    error => error.code === "ERR_ASSERTION" && error.message.includes("tcoHelper.js"));
  assert.throws(() => observeDisagreement(first,new Map()),/tco-call/);
  const proofs = records.map(({row}) => ({...proof,path:row.path,profile,sha256:row.sha256,modes:row.modes}));
  assert.throws(() => coverage(inventory,proofs),/unexpected credit/);
  const {summary,rows} = coverage(inventory,[],proofs);
  assert.deepEqual(summary.divergences,{files:2,variants:2});
  assert.equal(summary.totals.proved,0);
  assert.equal(differences(summary,rows).match(/Maximum call stack size exceeded/g).length,2);
});

test("Date changes on conversion stay outside the coverage total", () => {
  const profile = "dateMutation";
  const input = file("dt.setUTCFullYear(value);");
  const files = new Map(datePaths.map(path => [path,{...input.row,path}]));
  const inventory = {...corpus,files,read:() => input.source};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",
    files:datePaths};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const result = disagreements(inventory,[],manifest);
  assert.equal(result.length,4);
  const first = result[0];
  assert.throws(() => disagreements(inventory,[first],manifest));
  for (const change of [{files:datePaths.slice(1)}, {message:"wrong"}, {observed:"normal"}]) {
    assert.throws(() => disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  }
  for (const change of [{path:"other"}, {includes:["compareArray.js"]}, {modes:["strict"]},
    {flags:["async"]}, {features:["Temporal"]}, {harness:[]}]) {
    assert.throws(() => validateDate({...first.row,...change}));
  }
  const proofs = result.map(({row}) => ({...proof,path:row.path,profile,sha256:row.sha256}));
  assert.throws(() => coverage(inventory,proofs),/unexpected credit/);
  const {summary,rows} = coverage(inventory,[],proofs);
  assert.deepEqual(summary.divergences,{files:4,variants:8});
  assert.equal(summary.totals.proved,0);
  const report = differences(summary,rows);
  assert.match(report,/Date setters/);
  assert.match(report,/0001-01-01 01:02:03\.004/);
  assert.match(report,/0001-01-02 12:00:00\.000/);
  for (const path of datePaths) assert.equal(report.split(path).length,2);
});

test("the super assignment ordering failure is reserved for the exact original and error", () => {
  const profile = "smSuperSequence", path = superSequencePath;
  const input = file("class X extends Object { setX() { super.prop = 1; } }");
  const row = {...input.row,path,sha256:superSequenceDigest};
  const inventory = {...corpus,files:new Map([[path,row]]),read:() => input.source};
  const group = {profile,phase:"positive",expected:null,observed:"TypeError",message:superSequenceMessage,files:[path]};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  validateSuperSequence(row,profile);
  const sourceProof = {...proof,path,profile,sha256:row.sha256};
  assert.throws(() => observeSuperSequence(row,input.source,new Map(),"strict"));
  for (const change of [{flags:["onlyStrict"]},{modes:["strict"]},{sha256:"other"},{features:["Temporal"]}])
    assert.throws(() => validateSuperSequence({...row,...change},profile));
  for (const change of [{observed:"SyntaxError"},{message:"wrong"},{files:[]}])
    assert.throws(() => disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  assert.throws(() => coverage(inventory,[sourceProof]),/unexpected super assignment credit/);
  const {summary,rows} = coverage(inventory,[],[sourceProof]);
  assert.equal(summary.totals.proved,0);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
  const report = differences(summary,rows);
  assert.match(report,/Super property assignment/);
  assert.equal(report.split(path).length,2);
});

test("the super call ordering failure is reserved for the exact original and error", () => {
  const profile = "smSuperOrder", path = superOrderPath;
  const input = file("new beforeSwizzle();");
  const row = {...input.row,path,sha256:smSuperOrder.get(path).sha256};
  const inventory = {...corpus,files:new Map([[path,row]]),read:() => input.source};
  const group = {profile,phase:"positive",expected:null,observed:"TypeError",message:superOrderMessage,files:[path]};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  validateSuperOrder(row,profile);
  const sourceProof = {...proof,path,profile,sha256:row.sha256};
  assert.throws(() => observeSuperOrder(row,input.source,new Map(),"strict"));
  for (const change of [{flags:["onlyStrict"]},{modes:["strict"]},{sha256:"other"},{features:["Temporal"]}])
    assert.throws(() => validateSuperOrder({...row,...change},profile));
  for (const change of [{observed:"SyntaxError"},{message:"wrong"},{files:[]}])
    assert.throws(() => disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  assert.throws(() => coverage(inventory,[sourceProof]),/unexpected super call credit/);
  const {summary,rows} = coverage(inventory,[],[sourceProof]);
  assert.equal(summary.totals.proved,0);
  assert.deepEqual(summary.divergences,{files:1,variants:2});
  const report = differences(summary,rows);
  assert.match(report,/Super constructor lookup/);
  assert.equal(report.split(path).length,2);
});

test("a setYear clock disagreement cannot be credited or moved to a full-year profile", () => {
  const input = file("dt.setYear(value);");
  const files = new Map(legacyDatePaths.map(path => [path,{...input.row,path}]));
  const inventory = {...corpus,files,read:() => input.source};
  const profile = "annexDateHook";
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",files:legacyDatePaths};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const selected = disagreements(inventory,[],manifest);
  assert.equal(selected.length,2);
  const proofs = selected.map(({row}) => ({...proof,path:row.path,profile,sha256:row.sha256}));
  assert.throws(() => coverage(inventory,proofs),/unexpected credit/);
  assert.throws(() => disagreements(inventory,[],{...manifest,groups:[{...group,profile:"dateMutation"}]}));
  assert.throws(() => validateDate(selected[0].row,"dateMutation"));
  const {summary,rows} = coverage(inventory,[],proofs);
  assert.deepEqual(summary.divergences,{files:2,variants:4});
  assert.equal(summary.totals.proved,0);
  const report = differences(summary,rows);
  assert.match(report,/1901-01-01 01:02:03\.004/);
  assert.match(report,/1901-01-02 12:00:00\.000/);
  for (const path of legacyDatePaths) assert.equal(report.split(path).length,2);
});

test("an iterator exception on the wrong call cannot explain a closing failure", () => {
  const path = reentryPaths.find(p => p.endsWith("calls-next-from-inner.js"));
  const before = [["next","call",true,0,0],["next","normal",[456],false],
    ["return","call",true,0,0],["next","call",true,0,1]];
  const raw = {count:1,outcome:reentryMessage,events:[
    ...before,["next","normal",[],true],["return","throw","Test262Error"]]};
  const fixed = {count:1,outcome:"pass",events:[
    ...before,["next","throw","TypeError"],["return","normal",[],true]]};
  checkReentryTrace(path,raw,false);
  checkReentryTrace(path,fixed,true);
  assert.throws(() => checkReentryTrace(path,{...fixed,events:raw.events},true));
  assert.throws(() => checkReentryTrace(path,{...raw,events:fixed.events},false));
  for (const [index,bad] of [[1,["next","normal",[123],false]],[3,["next","call",false,0,1]],
    [4,["next","normal",["undefined"],true]],[5,["return","throw","TypeError"]]]) {
    assert.throws(() => checkReentryTrace(path,{...raw,events:raw.events.with(index,bad)},false));
  }
});

test("reentry while closing a suspended iterator stays outside the coverage total", () => {
  const profile = "iteratorResume";
  const input = file("it.return();","features: [iterator-helpers]");
  const files = new Map(reentryPaths.map(path => [path,{...input.row,path}]));
  const inventory = {...corpus,files,read:() => input.source};
  const group = {profile,phase:"positive",expected:null,observed:"Test262Error",
    message:reentryMessage,files:reentryPaths};
  const manifest = {revision:pin.revision,node:process.version,groups:[group]};
  const result = disagreements(inventory,[],manifest);
  assert.equal(result.length,12);
  const first = result[0];
  assert.throws(() => disagreements(inventory,[first],manifest));
  for (const change of [{files:reentryPaths.slice(1)}, {message:"wrong"}, {observed:"normal"}]) {
    assert.throws(() => disagreements(inventory,[],{...manifest,groups:[{...group,...change}]}));
  }
  for (const change of [{path:"other"}, {includes:["compareArray.js"]}, {modes:["strict"]},
    {flags:["async"]}, {features:[]}, {harness:[]}]) {
    assert.throws(() => validateReentry({...first.row,...change}));
  }
  const proofs = result.map(({row}) => ({...proof,path:row.path,profile,sha256:row.sha256}));
  assert.throws(() => coverage(inventory,proofs),/unexpected credit/);
  const {summary,rows} = coverage(inventory,[],proofs);
  assert.deepEqual(summary.divergences,{files:12,variants:24});
  assert.equal(summary.totals.proved,0);
  const report = differences(summary,rows);
  assert.match(report,/Iterator reentry/);
  for (const path of reentryPaths) assert.equal(report.split(path).length,2);
});

test("restricted accessor differences pin the exact getter pair, harness and failure", () => {
  assert.equal(throwTypeDiagnostics.size, 4);
  assert.equal(throwTypeProfile("test/built-ins/ThrowTypeError/unique-per-realm-function-proto.js"), "throwType");
  const helper = new Map([
    ["assert.js", ""], ["sta.js", "function Test262Error(m) { this.message = m; }"],
    ["propertyHelper.js", ""], ["wellKnownIntrinsicObjects.js", ""],
  ]);
  for (const [path, message] of throwTypeDiagnostics) {
    const profile = throwTypeProfile(path);
    const yaml = profile === "throwType" ? "" : "includes: [propertyHelper.js, wellKnownIntrinsicObjects.js]";
    const source = "throw new Test262Error(" + JSON.stringify(message) + ");";
    const c = file(source, yaml);
    const item = { ...c, profile, row: { ...c.row, path } };
    assert.equal(observeDisagreement(item, helper), 2);
    assert.throws(() => observeDisagreement({ ...item, source: "throw new Test262Error('wrong');" }, helper));
    assert.throws(() => observeDisagreement({ ...item, source: source.replace("Test262Error", "Error") }, helper));
    assert.throws(() => observeDisagreement({ ...item, row: { ...item.row, modes: ["strict"] } }, helper));
    const altered = new Map(helper);
    altered.set("assert.js", `
      const d = Object.getOwnPropertyDescriptor(Function.prototype, "arguments");
      Object.defineProperty(Function.prototype, "arguments", { set: d.get });
    `);
    assert.throws(() => observeDisagreement(item, altered));
    const inventory = { ...corpus, files: new Map([[path, item.row]]), read: () => c.source };
    const group = { profile, phase: "positive", expected: null, observed: "Test262Error", message, files: [path] };
    const manifest = { revision: pin.revision, node: process.version, groups: [group] };
    assert.deepEqual(disagreements(inventory, [], manifest), [item]);
    for (const change of [{ message: "" }, { observed: "normal" }, { files: [path,path] },
      { profile: profile === "throwType" ? "throwTypeHelper" : "throwType" }]) {
      assert.throws(() => disagreements(inventory, [], { ...manifest, groups: [{ ...group, ...change }] }));
    }
    const entry = { ...proof, path, profile, sha256: c.row.sha256 };
    const { summary, rows } = coverage(inventory, [], [entry]);
    assert.deepEqual(summary.divergences, { files: 1, variants: 2 });
    assert.equal(summary.totals.proved, 0);
    assert.match(differences(summary, rows), /Restricted function properties/);
  }
});

test("the with statement needs sloppy mode, an exact harness and a pinned engine observation", () => {
  const h = ["compareArray.js", "proxyTrapsHelper.js"];
  for (const [profile, helpers] of [["proxyWith", []], ["proxyWithLog", h],
    ["proxyWithProperty", ["propertyHelper.js"]]]) {
    const item = file("", "flags: [noStrict]\nincludes: [" + helpers.join(", ") + "]");
    route(item.row, profile);
    for (const patch of [{ flags: [] }, { flags: ["onlyStrict"] }, { modes: ["strict"] },
      { includes: [...helpers, "promiseHelper.js"] }, { harness: [] }]) {
      assert.throws(() => route({ ...item.row, ...patch }, profile));
    }
  }
  assert.equal(proxyWithDiagnostics.size, 7);
  for (const [path, message] of proxyWithDiagnostics) {
    const profile = proxyWithProfile(path);
    const sample = file("", "flags: [noStrict]" +
      (profile === "proxyWithLog" ? "\nincludes: [" + h.join(", ") + "]" : ""));
    const row = { ...sample.row, path };
    const inventory = { ...corpus, files: new Map([[path,row]]), read: () => sample.source };
    const group = { profile, phase: "positive", expected: null, observed: "Test262Error", message, files: [path] };
    const manifest = { revision: pin.revision, node: process.version, groups: [group] };
    assert.equal(disagreements(inventory, [], manifest).length, 1);
    for (const patch of [{ message: message + "!" }, { profile: "proxyWithProperty" },
      { observed: "normal" }, { files: [] }]) {
      assert.throws(() => disagreements(inventory, [], { ...manifest, groups: [{ ...group, ...patch }] }));
    }
    const cert = { path, sha256: row.sha256, modes: row.modes, profile };
    assert.throws(() => coverage(inventory, [cert]));
    const { summary, rows } = coverage(inventory, [], [cert]);
    assert.equal(summary.totals.proved, 0);
    assert.equal(summary.divergences.variants, 1);
    assert.match(differences(summary, rows), /Object environment records/);
  }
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

test("implicit arguments disagreements need their exact paths, helpers and single-mode receipts", () => {
  for (const profile of ["asyncEvalParams", "generatorEvalParams", "syncEvalParams"]) {
    const promise = profile === "asyncEvalParams";
    const flags = promise ? "generated, async, noStrict" : "generated, noStrict";
    const count = profile === "syncEvalParams" ? 56 : 32;
    const c = file("", (profile === "syncEvalParams" ? "" : "features: [globalThis]\r") + "flags: [" + flags + "]");
    const names = evalDifferences(profile);
    assert.equal(new Set(names).size, count);
    const files = new Map(names.map(path => [path, { ...c.row, path }]));
    const inventory = { ...corpus, files, read: () => c.source };
    const group = { profile, phase: "positive", expected: null, files: names,
      observed: promise ? "double $DONE" : "Test262Error", message: promise ? undefined : evalMissingThrow };
    const manifest = { revision: pin.revision, node: process.version, groups: [group] };
    const pending = disagreements(inventory, [], manifest);
    assert.equal(pending.length, count);
    for (const patch of [
      { files: names.slice(1) }, { observed: "normal" }, { message: "different" },
      { files: [...names].reverse() }, { files: [...names, names[0]] },
    ]) assert.throws(() => disagreements(inventory, [], { ...manifest, groups: [{ ...group, ...patch }] }));
    const records = names.map(path => ({ path, profile, sha256: c.row.sha256, modes: ["sloppy"] }));
    const result = coverage(inventory, [], records);
    assert.equal(result.summary.kernel.files, count);
    assert.equal(result.summary.totals.proved, 0);
    assert.deepEqual(result.summary.divergences, { files: count, variants: count });
    assert.throws(() => coverage(inventory, records));
    assert.throws(() => disagreements(inventory, pending, manifest));
    assert.throws(() => observeDisagreement({ ...pending[0], source: "void 0;" }, new Map()));
    assert.throws(() => observeDisagreement(pending[0], new Map([["assert.js", ""]])));
    assert.throws(() => route({ ...c.row, flags: ["onlyStrict"] }, profile));
  }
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
  const base = history(h, coverage(corpus, []).summary, "Before Test262", Date.parse("2026-12-27T14:59:59Z"));
  assert.throws(() => history(base, summary));
  assert.throws(() => history(base, summary, "Invalid,name"), /invalid milestone/);
  const current = history(base, summary, "Sample", Date.parse("2026-12-27T15:00:00Z"));
  assert.deepEqual(current.points.map(p => p.date), ["2026-12-27","2026-12-28"]);
  assert.deepEqual(history(current, summary, undefined, Date.parse("2027-03-21T12:00:00Z")), current);
  for (const date of ["2026-02-29", "2026-12-26", "2026-13-01", "12/28", undefined]) {
    const points = [base.points[0], { ...current.points[1], date }];
    assert.throws(() => history({ ...current, points }, summary), /date/);
  }
  assert.deepEqual(history(current, summary), current);
  assert.throws(() => history({ ...current, revision: "changed" }, summary));
  assert.throws(() => history({ ...current, files: 2 }, summary));
  assert.match(graph(summary, current), /1 \/ 1/);
  assert.match(graph(summary, current), /100\.0000%/);
  const page = historyTable(current).join("\n");
  assert.match(page, /every milestone from the \[empty baseline\]/);
  assert.ok(page.includes("| 0 | 2026-12-27 | Before Test262 | 0 | 0 |\n| 1 | 2026-12-28 | Sample | 1 | 2 |"));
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

test("the unobserved module graph requires five ordered dependencies and receives no credit", () => {
  const row = { ...file("", "flags: [async]\rfeatures: [top-level-await, dynamic-import]\rincludes: [asyncHelpers.js]").row, path: cyclePath };
  const inventory = { files: new Map([[cyclePath,row]]) };
  const dependencies = cycleTargets.map(specifier => ({ specifier }));
  const proof = { path: cyclePath, profile: cycleProfile, modes: row.modes, sha256: row.sha256, dependencies };
  route(row,cycleProfile);
  const { summary } = coverage(inventory,[],[],[proof]);
  assert.equal(summary.totals.proved,0);
  assert.equal(summary.divergences.files,0);
  assert.deepEqual(summary.unobserved,{ files:1,variants:2 });
  assert.deepEqual(summary.kernel.phases.positive,{ files:1,variants:2 });
  assert.throws(() => coverage(inventory,[proof]));
  assert.throws(() => coverage(inventory,[],[proof]));
  for (const bad of [undefined,dependencies.slice(1),dependencies.toReversed()]) {
    assert.throws(() => coverage(inventory,[],[],[{ ...proof,dependencies:bad }]));
  }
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
    assert.deepEqual(args, ["--run", "test262/SuggestValues.lean"]);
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
