import test from "node:test";
import assert from "node:assert/strict";
import { metadata, sha256 } from "./inventory.mjs";
import { payloadBytes, payloadInputs, payloadMetadata } from "./module-payload.mjs";
import payloads from "./module-payload.json" with {type:"json"};
import { observe, receipts, route } from "./check.mjs";
import { dependenciesFor, graphSources, linkDiagnostics, observeActive, observeReuse, observeOptions, observeDormant, observeImportScripts, observeModules, superMessage, superPath } from "./modules.mjs";

test("binary transport is lossless and rejects truncation, case changes and altered bytes", () => {
  const raw = Buffer.from([0,255,195,10]);
  const hash = sha256(raw);
  assert.deepEqual(payloadBytes("00ffc30a",hash),raw);
  assert.deepEqual(payloadBytes("",sha256(Buffer.alloc(0))),Buffer.alloc(0));
  for (const invalid of ["00ffc30a1","00ffc30aff","00ffc30a00","00ffc30a?","00FFC30A","00ffc30b"]) {
    assert.throws(() => payloadBytes(invalid,hash));
  }
});

test("text self-import uses the entry hash and a distinct type without a second file", () => {
  const path = "test/language/import/import-attributes/text-self.js";
  const row = {path,sha256:payloads[path].root,flags:["module"],modes:["module"],phase:"positive",type:null,
    includes:[],harness:["assert.js","sta.js"],features:["import-attributes","import-text"]};
  assert.deepEqual(payloadInputs({},row,[],"moduleText"),[]);
  assert.throws(() => payloadMetadata({...row,sha256:sha256("")},"moduleText"));
  assert.throws(() => payloadMetadata(row,"moduleBytes"));
  assert.throws(() => payloadInputs({},row,["./text-self.js"],"moduleText"));
  assert.throws(() => payloadInputs({},row,["../text-self.js"],"moduleText"));
});

const helpers = new Map([["assert.js", ""], ["sta.js", ""]]);
function sample(phase, body, dependency, type = "SyntaxError") {
  const source = "/*---\nflags: [module]\nnegative:\n  phase: " + phase + "\n  type: " + type + "\n---*/\n" + body;
  const row = metadata(source, "test/language/module/root.js");
  const dependencies = dependency === undefined ? [] : [{ specifier: "./a.js", source: dependency }];
  return { row, source, dependencies };
}

function positive(body) {
  const source = "/*---\nflags: [module]\n---*/\n" + body;
  return { row: metadata(source, "test/language/module/root.js"), source };
}

test("an unopened dynamic import does not call the host and preserves the correct Script value", () => {
  const make = (profile, body) => {
    const source = "/*---\nflags: [generated]\nfeatures: [dynamic-import]\n---*/\n" + body;
    const row = metadata(source, "test/language/expressions/dynamic-import/function.js");
    route(row, profile);
    return { row, source, profile };
  };
  const decl = make("dynamicDormant", "function fn() { return import(''); }");
  const expr = make("dynamicClosure", "(async () => import(''));");
  assert.equal(observeDormant([decl,expr], helpers), 4);
  for (const change of [{ flags: [] }, { features: ["dynamic-import","source-phase-imports"] },
    { includes: ["asyncHelpers.js"] }, { modes: ["strict"] }]) {
    assert.throws(() => route({ ...decl.row, ...change }, decl.profile));
  }
  for (const source of ["import('');", "function fn(){}; fn;","(async () => 1)"]) {
    assert.throws(() => observeDormant([{ ...decl, source }], helpers));
  }
  assert.throws(() => observeDormant([{ ...expr, dependencies: [] }], helpers));
});

test("a captured source-phase import preserves the original Script completion without loading", () => {
  const item = (profile,body) => {
    const source = "/*---\nflags: [generated]\nfeatures: [source-phase-imports, source-phase-imports-module-source, dynamic-import]\n---*/\n" + body;
    const row = metadata(source,"test/language/expressions/dynamic-import/syntax/valid/synthetic.js");
    route(row,profile);
    return { row, source, profile };
  };
  const decl = item("dynamicSourceDormant","function fn() { return import.source('unused.wasm'); }");
  const expr = item("dynamicSourceClosure","(async () => await import.source('unused.wasm'));");
  assert.equal(observeDormant([decl,expr],helpers),4);
  assert.throws(() => route(decl.row,"dynamicDormant"));
  for (const change of [{features:["dynamic-import"]}, {flags:["noStrict"]}, {modes:["sloppy"]},
    {features:["import-defer","dynamic-import"]}, {includes:["propertyHelper.js"]}]) {
    assert.throws(() => route({...decl.row,...change},decl.profile));
  }
  assert.throws(() => observeDormant([{...expr,profile:decl.profile}],helpers));
  assert.throws(() => observeDormant([{...decl,source:"import.source('opened').catch(() => {}); void 0;"}],helpers));
});

test("the reserved name resolves to an empty Wasm Module Source in both Script modes", () => {
  const harness = new Map(helpers);
  harness.set("assert.js", "var assert={sameValue(a,b){if(a!==b)throw Error('different');}};");
  const make = (body, name, sloppy) => {
    const source = "/*---\nflags: [generated" + (sloppy ? ", noStrict" : "") +
      "]\nfeatures: [source-phase-imports, source-phase-imports-module-source, dynamic-import]\n---*/\n" + body;
    const profile = sloppy ? "dynamicSourceObjectSloppy" : "dynamicSourceObject";
    const row = metadata(source, "test/language/expressions/dynamic-import/syntax/valid/" + name + ".js");
    route(row, profile);
    return { row, profile, source, dependencies: [] };
  };
  const expr = "import.source('<module source>')";
  const plain = make(expr, "direct", false);
  const scope = make("with (" + expr + ") {assert.sameValue(then,Promise.prototype.then);" +
    "assert.sameValue(constructor,Promise);}", "nested-with-expression-test", true);
  assert.equal(observeActive([plain,scope], harness), 3);
  for (const source of ["void 0", "import('<module source>')", "import.source('other')", expr + ";" + expr]) {
    assert.throws(() => observeActive([{ ...plain, source }], harness));
  }
  assert.throws(() => observeActive([{ ...plain, dependencies:[{specifier:"./unused.js",source:""}] }],harness));
  assert.throws(() => route(scope.row, plain.profile));
  assert.throws(() => route({ ...plain.row, features:["dynamic-import"] }, plain.profile));
});

test("module source intrinsics are realm-local and require each assertion", () => {
  const harness = new Map(helpers);
  harness.set("assert.js", "var assert={sameValue(a,b){if(!Object.is(a,b)) throw Error('value');}," +
    "throws(t,f){try{f()}catch(e){if(e.constructor===t)return}throw Error('error type')}};");
  harness.set("propertyHelper.js","function verifyProperty(o,k,d) {" +
    "assert.sameValue(o[k],d.value); if (d.configurable) delete o[k]; }");
  const header = "assert.sameValue(typeof $262.AbstractModuleSource,'function');";
  const build = (file, body, helper = false) => {
    const profile = helper ? "moduleSourceRealmHelper" : "moduleSourceRealm";
    const source = "/*---\nflags: [module]\nfeatures: [source-phase-imports]\n" +
      (helper ? "includes: [propertyHelper.js]\n" : "") + "---*/\n" + header + body;
    const row = metadata(source,"test/built-ins/AbstractModuleSource/" + file + ".js");
    route(row,profile);
    return {row,profile,source,dependencies:[]};
  };
  const length = build("length","verifyProperty($262.AbstractModuleSource,'length'," +
    "{value:0,writable:false,enumerable:false,configurable:true});",true);
  const ctor = build("throw-from-constructor","assert.throws(TypeError,()=>new $262.AbstractModuleSource());");
  const parent = build("proto","assert.sameValue(Object.getPrototypeOf($262.AbstractModuleSource),Function.prototype);");
  assert.equal(observeModules([length,ctor,parent,length],harness),4);
  assert.throws(() => route(ctor.row,length.profile));
  assert.throws(() => route({...length.row,features:[]},length.profile));
  assert.throws(() => route({...ctor.row,flags:[],modes:["sloppy","strict"]},ctor.profile));
  assert.throws(() => dependenciesFor({},ctor.row,["./other.js"],ctor.profile));
  assert.throws(() => observeModules([{...parent,source:header}],harness));
  assert.throws(() => observeModules([{...ctor,source:header+"assert.throws(TypeError,()=>{throw new TypeError()});"+header}],harness));
  const unchanged = new Map(harness);
  unchanged.set("propertyHelper.js","function verifyProperty() {}");
  assert.throws(() => observeModules([length],unchanged));
});

test("active scripts isolate fulfilled imports, empty requests and nested refusals", () => {
  const harness = new Map(helpers);
  harness.set("assert.js", "var assert={sameValue(a,b){if(a!==b)throw Error('different');}};");
  function sample(profile, file, body, load = true) {
    const one = profile.endsWith("Sloppy");
    const source = "/*---\nflags: [generated" + (one ? ", noStrict" : "") +
      "]\nfeatures: [dynamic-import]\n---*/\n" + body;
    const row = metadata(source, "test/language/expressions/dynamic-import/" + file + ".js");
    const dependencies = load ? [{ specifier: "./empty_FIXTURE.js", source: "// leaf" }] : [];
    return { row, source, dependencies, profile };
  }
  const leaf = sample("dynamicLeaf", "simple", "import('./empty_FIXTURE.js');");
  const inner = sample("dynamicLeafSloppy", "nested-with-expression-simple",
    "with(import('./empty_FIXTURE.js')) { assert.sameValue(then, Promise.prototype.then);" +
    "assert.sameValue(constructor, Promise); }");
  const empty = sample("dynamicDiagnostic", "block-empty-str-is-valid-assign-expr", "import('');", false);
  const nested = sample("dynamicDiagnosticSloppy", "nested-with-nested-imports",
    "with({}) { import(import(import('./empty_FIXTURE.js'))); }");
  route(leaf.row, leaf.profile);
  route(inner.row, inner.profile);
  assert.equal(observeActive([leaf,inner], harness), 3);
  assert.equal(observeActive([empty,nested], harness, true), 3);
  assert.throws(() => route(inner.row, leaf.profile));
  assert.throws(() => observeActive([leaf,empty], harness));
  assert.throws(() => observeActive([leaf], harness, true));
  assert.throws(() => observeActive([{ ...leaf, dependencies: [] }], harness));
  assert.throws(() => observeActive([{ ...leaf, source: "function f(){import('./empty_FIXTURE.js')}" }], harness));
  assert.throws(() => observeActive([{ ...leaf, dependencies: [{ ...leaf.dependencies[0], source: "export var x;" }] }], harness));
  assert.throws(() => observeActive([{ ...empty, source: "import('').catch(()=>{});" }], harness, true));
  assert.throws(() => observeActive([{ ...nested, source: "import(import('./empty_FIXTURE.js'));" }], harness, true));
});

test("calling and tagging an import result throw synchronously after one fresh request", () => {
  const harness = new Map(helpers);
  harness.set("assert.js", "var assert={throws(C,f){try{f()}catch(e){if(e.constructor===C)return;throw e}throw Error()}};");
  const prefix = "/*---\nfeatures: [dynamic-import]\n---*/\n";
  const arg = "assert.throws(TypeError,()=>{import('./empty_FIXTURE.js')();});";
  const tag = arg.replace(")();", ")`x`;");
  const make = (name, source) => {
    const path = "test/language/expressions/dynamic-import/syntax/valid/callexpression-" + name + ".js";
    return { source, row: metadata(source, path), profile: "dynamicInvoke",
      dependencies: [{ specifier: "./empty_FIXTURE.js", source: "// empty" }] };
  };
  const a = make("arguments", prefix + arg.repeat(4));
  const b = make("templateliteral", prefix + tag.repeat(3));
  route(a.row, a.profile);
  assert.equal(observeActive([a,b], harness), 4);
  assert.throws(() => route({ ...a.row, flags: ["generated"] }, a.profile));
  assert.throws(() => route({ ...a.row, path: "test/language/fake.js" }, a.profile));
  for (const source of [a.source + arg, b.source, a.source.replace("TypeError", "RangeError"),
    a.source.replace("import('./empty_FIXTURE.js')", "null"), a.source + "42;"]) {
    assert.throws(() => observeActive([{ ...a, source }], harness));
  }
});

test("two dynamic imports require the Module and async goals and the exact array helper", () => {
  const src = `/*---
flags: [module, async]
features: [top-level-await, promise-with-resolvers]
includes: [compareArray.js]
---*/`;
  const row = metadata(src, "test/language/module-code/order.js");
  route(row, "moduleAsyncOrder");
  for (const patch of [{ flags: ["async"] }, { flags: ["module"] }, { modes: ["strict"] },
    { features: ["top-level-await"] }, { includes: [] }, { harness: ["assert.js", "sta.js"] }]) {
    assert.throws(() => route({ ...row, ...patch }, "moduleAsyncOrder"));
  }
  assert.throws(() => route(row, "moduleOrderEdition"));
});

test("the module global helper captures this realm and cannot silently add more properties", () => {
  const source = `/*---
flags: [module]
includes: [fnGlobalObject.js]
---*/
import "./a.js";
var g = fnGlobalObject();
var x = 2;
if (g !== globalThis || g.x !== 7 || this !== undefined || x !== 2) throw new Error();
`;
  const row = metadata(source, "test/language/module/root.js");
  const dependencies = [{ specifier: "./a.js", source: 'Function("return this;")().x = 7;' }];
  const item = { row, source, dependencies, profile: "moduleGlobal" };
  const helper = 'var __globalObject=Function("return this;")(); function fnGlobalObject(){return __globalObject;}';
  const loaded = code => new Map([...helpers, ["fnGlobalObject.js", code]]);
  route(row, item.profile);
  assert.equal(observeModules([item], loaded(helper)), 1);
  for (const code of [
    helper + " var unexpected = true;",
    helper + " __globalObject = {};",
    helper + ' Object.defineProperty(globalThis,"__proto__",{value:null});',
    helper + ' Object.preventExtensions(globalThis);',
  ]) assert.throws(() => observeModules([item], loaded(code)));
  assert.throws(() => observeModules([item], helpers));
  assert.throws(() => route(row, "moduleLive"));
  for (const patch of [
    { flags: ["module", "generated"] }, { flags: [] }, { flags: ["module", "async"] },
    { modes: ["strict"] }, { includes: [] }, { harness: ["assert.js","sta.js"] },
  ]) assert.throws(() => route({ ...row, ...patch }, item.profile));
});

test("module vars shadow inherited names without changing the global object", () => {
  const base = `
    const before = Object.getPrototypeOf(globalThis);
    if (__proto__ !== undefined || this !== undefined) throw Error("module instantiation");
    var __proto__ = 2;
    export { __proto__ };
  `;
  const code = base + `
    if (__proto__ !== 2 || globalThis.__proto__ !== before ||
        Object.getPrototypeOf(globalThis) !== before ||
        Object.hasOwn(globalThis, "__proto__")) throw Error("module binding");
  `;
  assert.equal(observeModules([positive(code)], helpers), 1);
  for (const body of [base + "if (__proto__ === 2) throw Error();", "var = ;",
    'import "./missing.js";', "await Promise.reject(new Error());"]) {
    assert.throws(() => observeModules([positive(body)], helpers));
  }
  const item = positive(code);
  assert.throws(() => observeModules([{ ...item, row: { ...item.row, type: "TypeError" } }], helpers));
});

test("explicit Module graphs allow .mjs and .js in either direction and preserve live bindings", () => {
  const main = positive(`
    import { read } from "./dep.mjs";
    export let count = 1;
    if (read() !== 1) throw Error();
    count++;
    if (read() !== 2) throw Error();
  `);
  const dep = { specifier: "./dep.mjs",
    source: 'import { count } from "./root.js"; export function read() { return count; }' };
  const reverse = positive('import {x} from "./dep.js"; if (x !== 1) throw Error();');
  reverse.row.path = "test/language/module/root.mjs";
  const ok = { ...main, dependencies: [dep] };
  assert.equal(observeModules([ok, { ...reverse,
    dependencies: [{ specifier: "./dep.js", source: "export const x = 1;" }] }], helpers), 2);
  assert.throws(() => observeModules([{ ...ok, source: main.source.replace("!== 2", "!== 1") }], helpers));
  for (const specifier of ["./dep.cjs", "./dep.MJS", "../dep.mjs", "./1.mjs", "./a.mjs?q", "./dep.mjs.js/"]) {
    const bad = { ...positive(`import "${specifier}";`), dependencies: [{ specifier, source: "" }] };
    assert.throws(() => observeModules([bad], helpers));
  }
  const attrs = positive('import "./dep.mjs" with { type: "json" };');
  assert.throws(() => observeModules([{ ...attrs, dependencies: [{ ...dep, source: "" }] }], helpers));
});

test("local module proofs require the Module goal and the standard assertion harness", () => {
  const row = positive("export let x = 1;").row;
  const profiles = ["moduleLive", "moduleBindings", "moduleLocal", "moduleAwait", "moduleNamespace", "moduleNames", "moduleMeta"];
  for (const profile of profiles) {
    route(row, profile);
    route({ ...row, flags: ["generated", "module"] }, profile);
  }
  for (const mismatch of [
    { flags: [] }, { flags: ["module", "async"] }, { flags: ["raw", "module"] },
    { modes: ["strict"] }, { modes: ["sloppy", "strict"] }, { harness: [] },
    { includes: ["compareArray.js"] }, { phase: "parse" }, { type: "SyntaxError" },
  ]) {
    for (const profile of profiles) assert.throws(() => route({ ...row, ...mismatch }, profile));
  }
  assert.throws(() => route(row, "positive"));
});

test("raw hashbang modules have no harness and bindings rely on a fresh global", () => {
  const source = "#!\n/*---\nflags: [module, raw]\nfeatures: [hashbang]\n---*/";
  const row = metadata(source, "test/language/module/raw.js");
  route(row, "moduleHashbang");
  assert.equal(observeModules([{ row, source, profile: "moduleHashbang" }], new Map()), 1);
  assert.throws(() => route(row, "moduleBindings"));
  assert.throws(() => route({ ...row, flags: ["raw"] }, "moduleHashbang"));
  assert.throws(() => route({ ...row, harness: ["assert.js"] }, "moduleHashbang"));
  assert.throws(() => route({ ...row, features: [] }, "moduleHashbang"));
  const item = { ...positive("export var A;"), profile: "moduleBindings" };
  assert.equal(observeModules([item], helpers), 1);
  assert.throws(() => observeModules([item], new Map(helpers).set("sta.js", "var B;")));
});

test("module syntax gets its own goal without a Script directive", () => {
  const bad = sample("parse", "class await {}");
  route(bad.row, "moduleErrors");
  assert.throws(() => route({ ...bad.row, flags: [] }, "moduleErrors"));
  assert.throws(() => route(bad.row, "parse"));
  assert.throws(() => observe(bad, helpers));
  assert.equal(observeModules([bad], helpers), 1);
  assert.throws(() => observeModules([sample("parse", "export default await null;")], helpers));
});

test("link and runtime profiles require exact module flags, helpers and exception types", () => {
  const { row } = sample("resolution", "import './a.js';", "break;");
  const runtime = sample("runtime", "throw new TypeError();", undefined, "TypeError").row;
  route(row, "resolution");
  route(runtime, "moduleRuntime");
  route({ ...row, flags: ["module", "raw"], harness: [] }, "resolution");
  assert.throws(() => route({ ...row, flags: ["module", "raw"] }, "resolution"));
  assert.throws(() => route(runtime, "runtime"));
  assert.throws(() => route(row, "moduleRuntime"));
  assert.throws(() => route({ ...row, type: "ReferenceError" }, "resolution"));
  assert.throws(() => route({ ...runtime, type: "Unrecognized" }, "moduleRuntime"));
  for (const update of [{ flags: [] }, { flags: ["module", "async"] }, { modes: ["strict"] },
    { includes: ["other.js"] }, { harness: [] }]) {
    assert.throws(() => route({ ...row, ...update }, "resolution"));
    assert.throws(() => route({ ...runtime, ...update }, "moduleRuntime"));
  }
});

test("dependency lists bind names and exact source bytes to the root and to the pinned tree", () => {
  const c = sample("resolution", 'import {x} from "./a.js";');
  c.profile = "resolution";
  const record = (name, text) => {
    const path = "test/language/module/" + name;
    return [path, { path, sha256: sha256(text), text }];
  };
  const inventory = {
    auxiliary: new Map([record("child_FIXTURE.js", "export const y = 1;\r\n"),
      record("child_FIXTURE.mjs", "export const y = 2;"), record("child_FIXTURE.cjs", "")]),
    files: new Map([record("a.js", "export * from './child_FIXTURE.js';")]), read: r => r.text,
  };
  const [esm] = dependenciesFor(inventory, c.row, ["./child_FIXTURE.mjs"]);
  assert.equal(esm.source, "export const y = 2;");
  assert.equal(esm.sha256, sha256(esm.source));
  assert.throws(() => dependenciesFor(inventory, c.row, ["./child_FIXTURE.cjs"]));
  const names = ["./a.js", "./child_FIXTURE.js"];
  for (const invalid of [undefined, names.toReversed(), [...names, names[1]], ["./root.js"],
    ["../a.js"], ["/a.js"], ["./other.js"], ["./dir/a.js"], ["./a.js\n"], ["a.js"]]) {
    assert.throws(() => dependenciesFor(inventory, c.row, invalid));
  }
  c.dependencies = dependenciesFor(inventory, c.row, names);
  const pairs = graphSources(c);
  const check = echo => receipts([c], [["Case0.module", "Case0.moduleRun"]], [
    "'Case0.module' depends on axioms: [propext]",
    "'Case0.moduleRun' depends on axioms: [propext]",
    "source " + JSON.stringify(echo),
  ])[0];
  const proof = check(pairs);
  assert.equal(proof.dependencies.length, 2);
  assert.deepEqual(proof.dependencies[1], { specifier: names[1],
    path: "test/language/module/child_FIXTURE.js", sha256: sha256("export const y = 1;\r\n") });
  for (const invalid of [c.source, pairs.slice(1), pairs.slice(0, 2), pairs.toReversed(),
    [["./other.js", c.source], ...pairs.slice(1)],
    [...pairs.slice(0, 2), [names[1], pairs[2][1].replace("\r", "")]], [...pairs, pairs[2]]]) {
    assert.throws(() => check(invalid));
  }
});

test("a live graph receipt ties both proofs to one entry and the same dependency bytes", () => {
  const source = 'import {x,update} from "./a.mjs"; update(); if (x !== 4) throw new Error();';
  const c = { ...positive(source), profile: "moduleLive",
    dependencies: [{ specifier: "./a.mjs", path: "test/language/module/a.mjs",
      source: "export let x=2; export function update(){x=4;}" }] };
  const dep = c.dependencies[0];
  dep.sha256 = sha256(dep.source);
  route(c.row, c.profile);
  assert.equal(observeModules([c], helpers), 1);
  const lines = files => ["'Case7.proved' depends on axioms: [propext]",
    "'Case7.composed' does not depend on any axioms", "source " + JSON.stringify(files)];
  const audit = [["Case7.proved", "Case7.composed"]];
  const files = graphSources(c);
  const [proof] = receipts([c], audit, lines(files));
  assert.equal(proof.dependencies[0].sha256, dep.sha256);
  assert.deepEqual(Object.keys(proof.audit), audit[0]);
  assert.throws(() => receipts([c], audit, lines([files[0]])));
  assert.throws(() => receipts([c], audit, lines([files[0], ["./a.mjs", dep.source + " "]])));
  assert.throws(() => receipts([c], [["Case7.proved"]], lines(files)));
  assert.throws(() => receipts([c], [["Case7.module", "Case7.composed"]], lines(files)));
  assert.throws(() => receipts([c], [["Case7.proved", "Case8.composed"]], lines(files)));
  assert.throws(() => observeModules([{ ...c, dependencies: [{ ...dep,
    source: dep.source.replace("x=4", "x=3") }] }], helpers));
});

test("the namespace receiver discrepancy requires the pinned path, phase, constructor and message", () => {
  const input = sample("runtime", "throw new Test262Error(" + JSON.stringify(superMessage) + ");",
    undefined, "Test262Error");
  const row = { ...input.row, path: superPath };
  const item = { ...input, row, runtimeMessage: superMessage };
  const helpers = new Map([["assert.js", ""], ["sta.js", "class Test262Error extends Error {}"]]);
  assert.equal(observeModules([item], helpers), 1);
  for (const patch of [{ row: input.row }, { row: { ...row, phase: "resolution" } },
    { source: "throw new Test262Error('different')" }, { source: "export const x = 1" },
    { source: "throw new TypeError(" + JSON.stringify(superMessage) + ")" },
    { source: "import {bad} from './bad.js';" }, { runtimeMessage: "wrong" }]) {
    assert.throws(() => observeModules([{ ...item, ...patch }], helpers));
  }
});

test("a known live-import disagreement requires the exact linking error at its own path", () => {
  const [path, linkMessage] = linkDiagnostics.entries().next().value;
  const c = sample("resolution", 'import {missing} from "./a.js";', "export const z=5;");
  assert.equal(observeModules([c], helpers), 1);
  assert.throws(() => observeModules([{ ...c, linkMessage }], helpers));
  c.row.path = path;
  assert.throws(() => observeModules([{ ...c, linkMessage: linkMessage + "!" }], helpers));
  // The path matches but the missing-name diagnostic is different.
  assert.throws(() => observeModules([{ ...c, linkMessage }], helpers));
});

test("construction, linking and evaluation failures are not interchangeable", () => {
  const link = 'import {x} from "./a.js"; throw new TypeError();';
  const root = 'throw new SyntaxError();';
  const specs = [
    sample("resolution", link, "export const y = 0;"),
    sample("resolution", link, "break;"),
    sample("runtime", root),
    sample("runtime", link, "export const x = 0;", "TypeError"),
    sample("runtime", 'await import("./a.js");', "throw new RangeError();", "RangeError"),
  ];
  assert.equal(observeModules(specs, helpers), specs.length);
  for (const c of [
    sample("resolution", "class await {}"),
    sample("resolution", root),
    sample("resolution", link),
    sample("runtime", link, "break;"),
    sample("runtime", root, undefined, "ReferenceError"),
    sample("parse", root),
    sample("parse", link, "break;"),
  ]) assert.throws(() => observeModules([c], helpers));
});

function asynchronous(body, flags = "async, module", includes = "") {
  const source = "/*---\nflags: [" + flags + "]\nincludes: [" + includes + "]\n---*/\n" + body;
  return { source, row: metadata(source, "test/language/module/job.js") };
}

const asyncHelpers = new Map([
  ["assert.js", "var assert = { sameValue(a, b) { if (!Object.is(a, b)) throw Error(); } };"],
  ["sta.js", ""],
  ["doneprintHandle.js", 'function $DONE(e) { print(e ? "failure" : "Test262:AsyncTestComplete"); }'],
  ["compareArray.js", "assert.compareArray = function () { throw new Error(); };"],
]);

test("source requests distinguish coercion from a native rejection after loading", () => {
  const make = (body, dependencies) => {
    const source = "/*---\nflags: [generated, async]\nfeatures: [source-phase-imports, dynamic-import]\n---*/\n" + body;
    const row = metadata(source, "test/language/expressions/dynamic-import/catch/generated.js");
    const profile = "asyncSourceReject";
    route(row, profile);
    return { row, source, profile, dependencies };
  };
  const fixture = { specifier: "./leaf.mjs", source: "// empty\r\n" };
  const catchName = ".catch(e=>{assert.sameValue(e.name,'SyntaxError');}).then($DONE,$DONE);";
  const direct = make("import.source('./leaf.mjs')" + catchName, [fixture]);
  const abrupt = make("const x={toString(){throw 'stopped';}};" +
    "import.source(x).catch(e=>{assert.sameValue(e,'stopped');}).then($DONE,$DONE);", []);
  const coerced = make("const x={toString(){return './leaf.mjs';}};import.source(x)" + catchName, [fixture]);
  assert.equal(observeImportScripts([direct, abrupt, coerced], asyncHelpers), 6);
  for (const broken of [
    { ...abrupt, dependencies: [fixture] },
    { ...direct, dependencies: [] },
    { ...direct, source: direct.source.replace("import.source", "import") },
    { ...direct, source: direct.source.replace("leaf.mjs", "other.mjs") },
    { ...direct, source: direct.source.replace("SyntaxError", "TypeError") },
    { ...direct, source: direct.source.replace("leaf.mjs'", "leaf.mjs', {with:{type:'json'}}") },
    { ...direct, dependencies: [{ ...fixture, source: "export default 3;" }] },
    { ...direct, dependencies: [{ ...fixture, source: "// text\u2028export default 1" }] },
    { ...direct, row: { ...direct.row, features: ["dynamic-import"] } },
    { ...direct, row: { ...direct.row, flags: ["generated"] } },
  ]) assert.throws(() => observeImportScripts([broken], asyncHelpers));
});

test("two imports create distinct promises and reuse the actual static namespace", () => {
  const harness = new Map(asyncHelpers);
  harness.set("assert.js", harness.get("assert.js") + "assert.notSameValue=(x,y)=>{if(x===y)throw Error()};");
  const make = (name, flags, profile, text, specifier) => {
    const path = "test/language/expressions/dynamic-import/" + name + ".js";
    const source = "/*---\nfeatures: [dynamic-import]\n" + (flags ? "flags: [" + flags + "]\n" : "") + "---*/\n" + text;
    const row = metadata(source, path);
    route(row, profile);
    return { row, profile, source, dependencies: [{ specifier, source: "export const x=1;" }] };
  };
  const dep = "./dynamic-import-module_FIXTURE.js", mod = "./module-code_FIXTURE.js";
  const script = "const make=()=>import('" + dep + "'); const p=make(), q=make();assert.notSameValue(p,q);" +
    "for(const x of [p,q]) {assert.sameValue(x.constructor, Promise);" +
    "assert.sameValue(Object.getPrototypeOf(x),Promise.prototype);}";
  const fresh = make("always-create-new-promise", "", "dynamicFresh", script, dep);
  const pair = (file, checks) => "Promise.all([import('" + file + "'),import('" + file + "')])" +
    ".then(([x,y])=>{assert.sameValue(x,y);" + checks + "}).then($DONE,$DONE);";
  const asyncCase = make("reuse-namespace-object", "async", "asyncDynamicReuse", pair(dep, ""), dep);
  const staticCase = make("reuse-namespace-object-from-import", "async, module", "moduleAsyncReuse",
    "import * as ns from '" + mod + "';" + pair(mod,"assert.sameValue(ns,x);assert.sameValue(ns,y);"), mod);
  assert.deepEqual(observeReuse([fresh,asyncCase], harness), { sync: 2, async: 2 });
  assert.equal(observeModules([staticCase], harness), 1);
  assert.throws(() => route({ ...fresh.row, flags: ["generated"] }, fresh.profile));
  assert.throws(() => observeReuse([{ ...fresh, dependencies: [] }], harness));
  assert.throws(() => observeReuse([{ ...fresh, source: script.replace("q=make()", "q=p") }], harness));
  assert.throws(() => observeReuse([{ ...asyncCase, source: asyncCase.source.replace("x,y);", "1,1);") }], harness));
  assert.throws(() => observeModules([{ ...staticCase, source: pair(mod, "assert.sameValue(y,x);assert.sameValue(x,y);") }], harness));
});

test("a changed Promise global cannot replace the intrinsic import promise", () => {
  const harness = new Map(asyncHelpers);
  harness.set("fnGlobalObject.js","var __globalObject=globalThis; function fnGlobalObject(){return __globalObject}");
  const path = "test/language/expressions/dynamic-import/returns-promise.js";
  const specifier = "./dynamic-import-module_FIXTURE.js";
  const prefix = "/*---\nfeatures: [dynamic-import]\nincludes: [fnGlobalObject.js]\n---*/\n";
  const source = prefix + "const C=Promise; fnGlobalObject().Promise=function(){throw Error()};" +
    "const p=import('" + specifier + "'); assert.sameValue(p.constructor,C);" +
    "assert.sameValue(Object.getPrototypeOf(p),C.prototype);" +
    "for (const k of ['then','catch','finally']) assert.sameValue(p[k],C.prototype[k]);" +
    "for (const k of ['then','catch','finally']) assert.sameValue(Object.hasOwn(p,k),false);";
  const c = { row: metadata(source,path), source, profile: "dynamicIntrinsic",
    dependencies: [{ specifier, source: "export const x=1" }] };
  route(c.row,c.profile);
  assert.deepEqual(observeReuse([c],harness),{ sync: 2, async: 0 });
  assert.throws(() => route({ ...c.row, includes: [] },c.profile));
  assert.throws(() => observeReuse([{ ...c, source: source.replace("p.constructor,C","1,1") }],harness));
  assert.throws(() => observeReuse([{ ...c, source: source.replace("fnGlobalObject().Promise","globalThis.fake") }],harness));
});

test("self-import shares a module but retains both Script and Module request streams", () => {
  const harness = new Map(asyncHelpers);
  harness.set("fnGlobalObject.js","var __globalObject=globalThis; function fnGlobalObject(){return __globalObject}");
  const make = (mod,dep) => {
    const name = dep ? "eval-rqstd-once.js" : mod ? "eval-self-once-module.js" : "eval-self-once-script.js";
    const path = "test/language/expressions/dynamic-import/" + name;
    const specifier = dep ? "./eval-rqstd-once_FIXTURE.js" : "./" + name;
    const flags = mod ? "async, module" : "async";
    const prefix = "/*---\nfeatures: [dynamic-import]\nflags: [" + flags + "]\nincludes: [fnGlobalObject.js]\n---*/\n";
    const bump = "var global=fnGlobalObject();var isFirstScript = !global.evaluated;" +
      "global.evaluated=(global.evaluated||0)+1;";
    const request = "import('" + specifier + "')";
    const source = prefix + (dep ? "var global=fnGlobalObject();" : bump) +
      "var p=Promise.all([" + request + "," + request + "]).then(async()=>{" +
      "await " + request + ";await " + request + ";assert.sameValue(global." +
      (dep ? "test262,262" : mod ? "evaluated,1" : "evaluated,2") + ");});" +
      (dep || mod ? "" : "if(isFirstScript)") + "p.then($DONE,$DONE);";
    const row = metadata(source,path);
    const profile = mod ? "moduleAsyncDynamicOnce" : dep ? "asyncDynamicOnce" : "asyncDynamicOnceScript";
    route(row,profile);
    return { row, profile, source, dependencies: dep ? [{ specifier, source: "globalThis.test262=262;export default null" }] : [] };
  };
  const outer = make(false,true), dual = make(false,false), module = make(true,false);
  assert.deepEqual(observeReuse([outer,dual],harness),{ sync: 0, async: 4 });
  assert.equal(observeModules([module],harness),1);
  assert.throws(() => route({ ...module.row, flags: ["async"] },module.profile));
  assert.throws(() => route(outer.row,dual.profile));
  assert.throws(() => observeReuse([{ ...outer, dependencies: [] }],harness));
  assert.throws(() => observeReuse([{ ...dual, source: dual.source.replace("if(isFirstScript)","") }],harness));
  assert.throws(() => observeReuse([{ ...dual, source: dual.source.replace(/await import\([^)]+\);/,"") }],harness));
  assert.throws(() => observeModules([{ ...module, source: module.source.replace("global.evaluated,1","2,2") }],harness));
});

test("numeric-leading dependencies are private to the import option profiles", () => {
  const prefix = "test/language/expressions/dynamic-import/import-attributes/";
  const profile = "asyncDynamicOptionLoad";
  const make = (name, json, body) => {
    const source = "/*---\nfeatures: [dynamic-import, import-attributes" +
      (json ? ", json-modules, Symbol, Proxy" : "") + "]\nflags: [async]\n---*/\n" + body;
    const row = metadata(source, prefix + name + ".js");
    route(row, profile);
    const file = "2nd-param_FIXTURE." + (json ? "json" : "js");
    const text = json ? "262" : "export default 262;";
    const path = prefix + file;
    const input = { files: new Map(), read: r => r.source, auxiliary: new Map([
      [path, { path, source: text, sha256: sha256(text) }],
    ]) };
    assert.throws(() => dependenciesFor(input, row, ["./" + file], "asyncDynamic"));
    for (const bad of ["./2nd-param_FIXTURE.mjs", "../" + file, "./0.js", "./other.js"]) {
      assert.throws(() => dependenciesFor(input, row, [bad], profile));
    }
    const dependencies = dependenciesFor(input, row, ["./" + file], profile);
    return { source, row, profile, dependencies };
  };
  const pair = make("2nd-param-with-undefined", false,
    "Promise.all([import('./2nd-param_FIXTURE.js',{}),import('./2nd-param_FIXTURE.js',{with:undefined})])" +
    ".then(([a,b])=>{assert.sameValue(a.default,262);assert.sameValue(b.default,262);}).then($DONE,$DONE);");
  const json = make("2nd-param-with-enumeration-enumerable", true,
    "var log=[];var withObj={get type(){log.push('type');return 'json';}};" +
    "import('./2nd-param_FIXTURE.json',{with:withObj}).then(m=>assert.sameValue(m.default,262)).then($DONE,$DONE);" +
    "assert.sameValue(log.length,1);assert.sameValue(log[0],'type');");
  assert.equal(observeImportScripts([pair,json], asyncHelpers), 4);
  for (const [item, source] of [
    [json,json.source.replace("'json';", "'text';")], [json,json.source + "Promise.resolve()"],
    [pair,pair.source.replace("import('./2nd-param_FIXTURE.js',{})", "Promise.resolve({default:262})")],
    [pair,pair.source.replace("{with:undefined}", "{with:{kind:'x'}}")],
  ]) assert.throws(() => observeImportScripts([{ ...item, source }], asyncHelpers));
});

test("abrupt GetValue precedes import creation and requires both original error constructors", () => {
  const harness = new Map(asyncHelpers);
  harness.set("sta.js", "class Test262Error extends Error {} globalThis.Test262Error = Test262Error;");
  harness.set("assert.js", harness.get("assert.js") +
    " assert.throws=function(C,fn){try{fn();}catch(e){if(e.constructor===C)return;}throw Error();};");
  const source = "/*---\nfeatures: [dynamic-import]\n---*/\n" +
    "var x={get key(){throw new Test262Error()}};" +
    "assert.throws(Test262Error,()=>import(x.key));assert.throws(ReferenceError,()=>import(absent));";
  const row = metadata(source, "test/language/expressions/dynamic-import/assign-expr-get-value-abrupt-throws.js");
  const item = { source, row, profile: "dynamicArgumentAbrupt" };
  route(row, item.profile);
  assert.equal(observeOptions([item], harness), 2);
  assert.throws(() => route({ ...row, path: row.path + "x" }, item.profile));
  for (const changed of [source.replaceAll("Test262Error", "TypeError"),
    source + "import('forbidden').catch(()=>{});void 0;", source + "42;"]) {
    assert.throws(() => observeOptions([{ ...item, source: changed }], harness));
  }
});

test("an interrupted operand or invalid options never reach the loader", () => {
  const local = new Map(asyncHelpers);
  local.set("assert.js", local.get("assert.js") +
    " assert.throws=function(C,fn){try{fn();}catch(e){if(e.constructor===C)return;}throw Error();};");
  const prefix = "test/language/expressions/dynamic-import/import-attributes/";
  const make = (name, async, body) => {
    const source = "/*---\nfeatures: [dynamic-import, import-attributes]\nflags: [" +
      (async ? "async" : "") + "]\n---*/\n" + body;
    const row = metadata(source, prefix + name + ".js");
    const profile = async ? "asyncDynamicOptionFault" : "dynamicOptionAbrupt";
    route(row, profile);
    return { profile, source, row };
  };
  const early = make("2nd-param-evaluation-abrupt-throw", false,
    "var i=0;function fail(){throw Error();} assert.throws(Error,()=>import(i++,fail()));" +
    "assert.sameValue(i,1);assert.sameValue(i,1);");
  const later = make("2nd-param-get-with-error", true,
    "var x={};import('./target.js',{get with(){throw x;}}).catch(e=>assert.sameValue(e,x)).then($DONE,$DONE);");
  const both = make("2nd-param-evaluation-sequence", false,
    "var log=[]; import(log.push('first'),(log.push('second'),undefined)).then(null,function(){});" +
    "assert.sameValue(log.length,2);assert.sameValue(log[0],'first');assert.sameValue(log[1],'second');");
  both.profile = "dynamicOptionOrder";
  both.dependencies = [];
  route(both.row, both.profile);
  assert.equal(observeOptions([early,later,both], local), 6);
  assert.throws(() => observeOptions([{ ...both, dependencies: undefined }], local));
  assert.throws(() => observeOptions([{ ...both, source: both.source.replace("import(log", "import(1+log") }], local));
  assert.throws(() => observeOptions([{ ...both, source: both.source.replace(".then(null,function(){})", "") }], local));
  assert.throws(() => route(early.row, later.profile));
  assert.throws(() => route({ ...later.row, features: ["dynamic-import"] }, later.profile));
  assert.throws(() => observeOptions([{ ...later, dependencies: [] }], local));
  for (const source of [
    later.source + "\n42;", later.source + "\n$DONE();",
    later.source.replace("assert.sameValue(e,x)", "void 0"),
    later.source.replace("throw x", "return {}").replace("assert.sameValue(e,x)", "assert.sameValue(x,x)"),
    later.source.replace(".then($DONE,$DONE)", ".then(()=>$DONE(null),$DONE)"),
  ]) assert.throws(() => observeOptions([{ ...later, source }], local));
});

test("computed imports keep request order, self re-exports, and the Script mode", () => {
  const harness = new Map(asyncHelpers);
  harness.set("asyncHelpers.js", "function asyncTest(fn) { fn().then(() => $DONE(), $DONE); }");
  const make = (flags, profile) => {
    const source = "/*---\nfeatures: [dynamic-import]\nincludes: [asyncHelpers.js]\nflags: [" + flags + "]\n---*/\n" +
      "async function work(){ const dir='./'; const z=await import(dir+'z.js');" +
      "assert.sameValue(z.alias, 7); assert.sameValue(z.default, 7);" +
      "const a=await import(dir+'a.js'); assert.sameValue(a.alias, 9); assert.sameValue(a.default, 9); }\n" +
      "asyncTest(work);";
    const row = metadata(source, "test/language/expressions/dynamic-import/order.js");
    route(row, profile);
    const names = ["./z.js", "./a.js"];
    const auxiliary = new Map(names.map((name, i) => {
      const path = row.path.replace("order.js", name.slice(2));
      const text = "export var n=" + (7 + 2 * i) + ";export {n as alias} from '" + name + "';export default n;";
      return [path, { path, source: text, sha256: sha256(text) }];
    }));
    const data = { auxiliary, files: new Map(), read: record => record.source };
    assert.throws(() => dependenciesFor(data, row, names, "asyncDynamic"));
    assert.throws(() => dependenciesFor(data, row, [names[0],names[0]], profile));
    return { row, source, profile, dependencies: dependenciesFor(data, row, names, profile) };
  };
  const item = make("async", "asyncDynamicArgument");
  const sloppy = make("async, noStrict", "asyncDynamicArgumentSloppy");
  assert.equal(observeImportScripts([item, sloppy], harness), 3);
  for (const change of [{ flags: ["async", "noStrict"] }, { modes: ["strict"] },
    { features: ["dynamic-import", "import-attributes"] }, { includes: [] }]) {
    assert.throws(() => route({ ...item.row, ...change }, item.profile));
  }
  for (const change of [{ dependencies: item.dependencies.toReversed() },
    { source: item.source + "\ntrue;" }, { source: item.source + "\n$DONE();" },
    { source: item.source.replace("assert.sameValue(z.alias, 7);", "") }]) {
    assert.throws(() => observeImportScripts([{ ...item, ...change }], harness));
  }
});

function rejection(body, dependencies = [], profile = "asyncDynamic") {
  const flags = profile.startsWith("moduleAsync") ? "generated, module, async" : "generated, async";
  const source = "/*---\nfeatures: [dynamic-import]\nflags: [" + flags + "]\n---*/\n" + body;
  const row = metadata(source, "test/language/module/job.js");
  return { source, row, dependencies, profile };
}

test("both Script modes and a Module import JavaScript under the Module goal", () => {
  const deps = [{ specifier: "./a.js", source: "var x; function x() {}" }];
  const body = "import('./a.js').catch(e=>{assert.sameValue(e.name,'SyntaxError');}).then($DONE,$DONE);";
  const script = rejection(body, deps);
  const mod = rejection(body, deps, "moduleAsyncDynamic");
  for (const item of [script, mod]) {
    route(item.row, item.profile);
    assert.throws(() => route({ ...item.row, features: [] }, item.profile));
    assert.throws(() => route({ ...item.row, features: ["dynamic-import", "import-defer"] }, item.profile));
  }
  assert.throws(() => route(script.row, mod.profile));
  assert.throws(() => route(mod.row, script.profile));
  assert.equal(observeImportScripts([script], asyncHelpers), 2);
  assert.equal(observeModules([mod], asyncHelpers), 1);
  // A fulfilled import bypasses catch. Require the actual assertion.
  const empty = [{ specifier: "./a.js", source: "" }];
  assert.throws(() => observeImportScripts([{ ...script, dependencies: empty }], asyncHelpers));
  assert.throws(() => observeModules([{ ...mod, dependencies: empty }], asyncHelpers));
  assert.throws(() => observeImportScripts([rejection("assert.sameValue(1,1);$DONE();", deps)], asyncHelpers));
  assert.throws(() => observeImportScripts([rejection("$DONE();")], asyncHelpers));
  assert.throws(() => observeImportScripts([rejection("assert.sameValue(1,1);assert.sameValue(1,1);$DONE();")], asyncHelpers));
});

test("a self import waits for the original evaluation and reuses its binding", () => {
  const body = "globalThis.runs=(globalThis.runs??0)+1; export let x=0;" +
    "import('./job.js').then(m=>{assert.sameValue(m.x,3);assert.sameValue(runs,1);})" +
    ".then($DONE,$DONE).catch($DONE); x=3;";
  const mod = rejection(body, [], "moduleAsyncThen");
  route(mod.row, mod.profile);
  assert.equal(observeModules([mod], asyncHelpers), 1);
  for (const wrong of ["x=4;", "throw Error();"]) {
    assert.throws(() => observeModules([{ ...mod, source: mod.source.replace("x=3;", wrong) }], asyncHelpers));
  }
  assert.throws(() => observeModules([{ ...mod, dependencies: [{ specifier: "./other.js", source: "" }] }], asyncHelpers));
  const script = rejection("import('./a.js').then(m=>{assert.sameValue(m.x,2);}).then($DONE,$DONE).catch($DONE);",
    [{ specifier: "./a.js", source: "export var x=2;" }], "asyncThen");
  route(script.row, script.profile);
  assert.equal(observeImportScripts([script], asyncHelpers), 2);
  assert.throws(() => route(script.row, "asyncThenGlobal"));
  assert.throws(() => observeImportScripts([{ ...script, profile: "asyncThenGlobal" }], asyncHelpers));
});

test("namespace callbacks inherit their caller goal and validate the exact assertion count", () => {
  const body = "import('./a.js').then(ns=>{assert.sameValue(ns.x,7);}).then($DONE,$DONE).catch($DONE);";
  const deps = [{ specifier: "./a.js", source: "export const x=7;" }];
  const item = rejection(body, deps, "asyncSpace");
  item.row.path = "test/language/expressions/dynamic-import/namespace/await-ns-extensible.js";
  route(item.row, "asyncSpace");
  assert.equal(observeImportScripts([item], asyncHelpers), 2);
  for (const source of [
    item.source.replace("assert.sameValue(ns.x,7);", ""),
    item.source.replace("assert.sameValue(ns.x,7);", "assert.sameValue(ns.x,7);assert.sameValue(ns.x,7);"),
    item.source.replace("ns.x,7", "ns.x,8"),
  ]) assert.throws(() => observeImportScripts([{ ...item, source }], asyncHelpers));
  for (const dependencies of [[], [...deps, { specifier: "./b.js", source: "" }],
    [{ specifier: "./a.js", source: "export const x=7,then=undefined;" }]]) {
    assert.throws(() => observeImportScripts([{ ...item, dependencies }], asyncHelpers));
  }
  for (const [flag, profile, mode] of [
    ["noStrict", "asyncSpaceSloppy", "sloppy"], ["onlyStrict", "asyncSpaceStrict", "strict"],
  ]) {
    const source = item.source.replace("generated, async", "generated, " + flag + ", async");
    const row = metadata(source, item.row.path);
    route(row, profile);
    assert.deepEqual(row.modes, [mode]);
    assert.equal(observeImportScripts([{ ...item, profile, row, source }], asyncHelpers), 1);
    assert.throws(() => route(row, "asyncSpace"));
    assert.throws(() => route({ ...row, modes: ["sloppy","strict"] }, profile));
  }
  const mod = rejection(body, deps, "moduleAsyncSpace");
  mod.row.path = item.row.path;
  route(mod.row, mod.profile);
  assert.equal(observeModules([mod], asyncHelpers), 1);
  assert.throws(() => route(mod.row, "asyncSpace"));
  assert.throws(() => route({ ...mod.row, features: ["dynamic-import", "import-defer"] }, mod.profile));
});

test("an unavailable dynamic request needs a checked host absence", () => {
  const specifier = "./THIS_FILE_DOES_NOT_EXIST.js";
  const source = "import('" + specifier + "').catch(e=>{assert.sameValue(typeof e,'object');}).then($DONE,$DONE);";
  const item = rejection(source, [], "asyncMissing");
  const inv = { files: new Map(), auxiliary: new Map() };
  assert.deepEqual(dependenciesFor(inv, item.row, [], item.profile), []);
  route(item.row, item.profile);
  assert.equal(observeImportScripts([item], asyncHelpers), 2);
  assert.throws(() => observeImportScripts([rejection(source)], asyncHelpers));
  assert.throws(() => observeImportScripts([rejection(source.replace(specifier, "./wrong.js"), [], item.profile)], asyncHelpers));
  for (const db of Object.values(inv)) {
    db.set("test/language/module/" + specifier.slice(2), {});
    assert.throws(() => dependenciesFor(inv, item.row, [], item.profile));
    db.clear();
  }
});

test("async Module proofs have their own metadata and exactly one Module observation", () => {
  for (const flags of ["module, async", "async, module", "generated, async, module"]) {
    const { row } = asynchronous("await 0; $DONE();", flags);
    route(row, "moduleAsync");
    route(row, "moduleAsyncLoop");
    route(row, "moduleAsyncTree");
    const ticks = asynchronous("", flags, "compareArray.js");
    route(ticks.row, "moduleAsyncTicks");
    assert.throws(() => route(row, "moduleAsyncTicks"));
    assert.throws(() => route(ticks.row, "moduleAsyncLoop"));
    assert.throws(() => route(ticks.row, "moduleAsyncTree"));
    assert.throws(() => observeModules([{ ...ticks, failedReaction: true }], asyncHelpers));
    for (const profile of ["async", "moduleLocal", "moduleAwait", "moduleLive"]) {
      assert.throws(() => route(row, profile));
    }
    for (const patch of [
      { flags: ["async"] }, { flags: ["module"] }, { flags: ["async", "module", "raw"] },
      { flags: ["async", "module", "module"] }, { modes: ["strict"] },
      { harness: ["assert.js","sta.js"] }, { type: "TypeError" }, { phase: "runtime" },
    ]) assert.throws(() => route({ ...row, ...patch }, "moduleAsync"));
  }
  assert.throws(() => route(asynchronous("", "module, async", "compareArray.js").row, "moduleAsync"));
});

test("async modules require both evaluation and one successful completion after jobs", () => {
  const a = asynchronous("await 0; if (this !== undefined) throw 0; $DONE();");
  const b = asynchronous("Promise.resolve().then(() => $DONE());", "module, async");
  const c = asynchronous('import { x } from "./a.js"; assert.sameValue(x, 3); $DONE();', "generated, async, module");
  c.dependencies = [{ specifier: "./a.js", source: "export const x = await Promise.resolve(3);" }];
  assert.equal(observeModules([a,b,c], asyncHelpers), 3);
  for (const body of [
    "await 1;",
    "$DONE(Error());",
    "$DONE(); await Promise.reject(1);",
    "$DONE(); await new Promise(() => {});",
    "$DONE(); Promise.reject(Error('late'));",
    "$DONE(); Promise.resolve().then(() => $DONE());",
    'print("Test262:AsyncTestComplete");',
    'if (typeof report !== "undefined") report(false); print("Test262:AsyncTestComplete");',
    'try { assert.sameValue(1, 2); } catch {} $DONE();',
  ]) assert.throws(() => observeModules([asynchronous(body)], asyncHelpers), body);
  const hidden = asynchronous("try { assert.compareArray([]); } catch {} $DONE();", "module, async", "compareArray.js");
  assert.throws(() => observeModules([hidden], asyncHelpers));
  for (const patch of [
    { harness: ["assert.js", "sta.js"] }, { modes: ["strict"] }, { phase: "parse", type: "SyntaxError" },
    { flags: ["module"] }, { flags: ["async"] }, { flags: ["async", "module", "onlyStrict"] },
    { flags: ["async", "module", "module"] }, { includes: ["compareArray.js"] },
  ]) assert.throws(() => observeModules([{ ...a, row: { ...a.row, ...patch } }], asyncHelpers));
  assert.throws(() => observeModules([a], helpers));
});

test("awaited property names require each comparison and one successful report", () => {
  const header = "/*---\nflags: [generated, async, module]\nfeatures: [computed-property-names, top-level-await]\n---*/\n";
  const body = "try { let o = { [await 8]: 17 }; assert.sameValue(o[String(await 8)], 17); } catch (e) { $DONE(e); } $DONE();";
  const source = header + body;
  const row = metadata(source, "test/language/module/keys.js");
  const profile = "moduleAsyncKeys";
  const item = { row, source, profile };
  route(row, profile);
  assert.equal(observeModules([item], asyncHelpers), 1);
  for (const change of [
    { features: ["top-level-await"] }, { features: [...row.features, "class-static-fields-public"] },
    { flags: ["async", "module"] }, { includes: ["asyncHelpers.js"] },
    { modes: ["strict"] }, { harness: ["assert.js", "sta.js"] },
  ]) assert.throws(() => route({ ...row, ...change }, profile));
  for (const change of [
    { source: source.replace("], 17", "], 18") }, { source: source.replace("assert.", "if (false) assert.") },
    { source: source + "$DONE();" }, { dependencies: [{ specifier: "./spare.js", source: "" }] },
    { source: header + "$DONE();" }, { failedReaction: true },
  ]) assert.throws(() => observeModules([{ ...item, ...change }], asyncHelpers));
});

test("JSON modules bind the attribute, realm, number of exports and every fixture", () => {
  const header = "/*---\nflags: [module]\nfeatures: [import-attributes, json-modules]\n---*/\n";
  const source = header + `
    import value from './lib.json' with {type:'json'};
    import * as ns from './lib.json' with {type:'json'};
    if (value !== ns.default || Object.getPrototypeOf(value) !== Object.prototype ||
        Object.getOwnPropertyNames(ns).length !== 1 || !Object.is(value.zero, -0) ||
        !Object.hasOwn(value,'__proto__') || value.__proto__.p !== 3) throw Error("wrong JSON module");
  `;
  const row = metadata(source, "test/language/module/root.js");
  const dependencies = [{ specifier: "./lib.json", source: '{"__proto__":{"p":3},"zero":-0}' }];
  const item = { row, source, dependencies, profile: "moduleJSON" };
  route(row, item.profile);
  assert.equal(observeModules([item], helpers), 1);
  for (const profile of ["moduleJSONProperty", "moduleAsyncJSON"]) assert.throws(() => route(row, profile));
  for (const patch of [
    { features: ["json-modules"] }, { flags: ["module", "raw"] },
    { includes: ["propertyHelper.js"] }, { modes: ["strict"] },
    { harness: ["assert.js","sta.js","doneprintHandle.js"] },
  ]) assert.throws(() => route({ ...row, ...patch }, item.profile));
  for (const change of [
    { dependencies: [] },
    { dependencies: [...dependencies, { specifier: "./unused.json", source: "true" }] },
    { source: source.replace("with {type:'json'}", "") },
    { source: source.replace("type:'json'", "type:'json',unknown:'key'") },
    { dependencies: [{ specifier: "./lib.json", source: "{x:1}" }] },
    { dependencies: [{ ...dependencies[0], source: dependencies[0].source.replace("-0", "0") }] },
  ]) assert.throws(() => observeModules([{ ...item, ...change }], helpers));
});
