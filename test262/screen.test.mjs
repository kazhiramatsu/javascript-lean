import test from "node:test";
import assert from "node:assert/strict";
import { annexMethod } from "./annex-methods.mjs";
import { generalScriptProfile, scanCandidates, selectorFor, selectorPasses } from "./check.mjs";
import { readFileSync } from "node:fs";
import { memoryLimit } from "../tests/lean.mjs";
import { selectorCosts, selectWithImports, selection, compareSuggestions, probeNames, screenName, screenRows, screenImports, screenBuilds, screenOutput } from "./screen.mjs";

test("discovery routes scalar, binding and Intl programs to their own Lean selectors", () => {
  const seen = new Set();
  for (const name of ["Scalar","ScriptBindings","IntlRecords","IntlTime"]) {
    const file = "test262/Suggest" + name + ".lean";
    const text = readFileSync(new URL("../"+file,import.meta.url),"utf8");
    const arms = [...text.matchAll(/\| \["(\w+)"\](?= \| | => do$)/gm)];
    assert.ok(arms.length > 0,file);
    for (const [,kind] of arms) {
      assert.ok(!seen.has(kind),kind);
      seen.add(kind);
      assert.equal(selectorFor(kind),file,kind);
    }
  }
  for (const sentinel of ["operatorHooks","operatorEval","whiteScript","tailPositionStrict",
    "intlPluralSpecial","intlDateOffset","intlHourHelper","intlDurationTemporal"]) {
    assert.ok(seen.has(sentinel),sentinel);
  }
});

test("site-specific Annex B profiles leave ordinary descriptor and constructor discovery intact", () => {
  assert.equal(generalScriptProfile([]), "positive");
  for (const [helper,profile,leaf,web] of [
    ["propertyHelper.js","properties","length.js","annexMethods"],
    ["isConstructor.js","constructors","not-a-constructor.js","annexConstructors"],
  ]) {
    assert.equal(generalScriptProfile([helper]),profile);
    assert.equal(annexMethod("test/annexB/built-ins/String/prototype/link/"+leaf),web);
    assert.equal(annexMethod("test/built-ins/Object/defineProperty/"+leaf),undefined);
    assert.equal(generalScriptProfile([helper,"unknown.js"]),undefined);
  }
});

test("selector estimates count each source once and share imports across drivers", () => {
  const drivers = { one:"import Test262One\n", two:"import Test262Two\n" };
  const source = name => name === "Test262Both" ? "" : "import Test262Both\n";
  const candidates = ["a","b/f","a"].map((tag,i) => JSON.stringify(["s"+i,tag,"","木"]));
  const cost = input => selectorCosts(input,tag => tag === "a" ? "one" : "two",name => drivers[name],source);
  const bytes = i => Buffer.byteLength(candidates[i])+1;
  assert.deepEqual(cost(candidates),{inputs:3,modules:3,drivers:[
    {name:"one",inputs:2,bytes:bytes(0)+bytes(2),modules:2,kinds:{a:2}},
    {name:"two",inputs:1,bytes:bytes(1),modules:2,kinds:{"b/f":1}},
  ]});
  assert.throws(() => cost(candidates.concat(candidates)));
  assert.deepEqual(cost([]),{inputs:0,modules:0,drivers:[]});
});

test("focused calendar, agent and typed array selection uses the narrower drivers", () => {
  for (const [name, profiles] of Object.entries({
    Civil: ["temporalFault", "temporalMerge", "temporalDay", "temporalEnd", "temporalSeries", "temporalChain", "temporalBoundary",
      "temporalCycle", "temporalSpan", "temporalYearTable", "temporalFrom", "temporalMoveDate", "temporalMoveTime", "temporalMoveZoned", "temporalMoveMonth", "temporalOrdinal", "temporalRows",
      "temporalDistance",
      "temporalPairDate", "temporalPairTime", "temporalPairMonth", "temporalPairZoned",
      "temporalWrap", "temporalMatrixDate", "temporalMatrixTime", "temporalMatrixZoned", "temporalMatrixMonth"],
    Standard: ["mathExact", "intrinsicPresence", "jsonDirect", "jsonControlLoop", "jsonMember", "jsonCoercion", "jsonReviver", "jsonReviverOrder",
      "jsonGetter", "jsonTrap", "jsonVisibility", "jsonWrapper", "jsonSourceScalar", "jsonSourceContainer", "jsonForwardAppend", "jsonForwardReplace", "jsonStringify", "jsonStringMethods", "jsonStringNumber", "jsonStringEscapes", "jsonStringProxy", "jsonStringProxyRealm", "jsonCallback", "jsonBigInt", "jsonBigIntRealm", "jsonRaw", "jsonRawBrand", "jsonRawShape", "jsonRawWrite", "jsonNamespace", "jsonGetterOrder", "jsonReplacerHolder", "jsonArrayExit", "jsonNonHook", "jsonIgnoredKeys", "jsonHookArguments", "jsonReplacerSwitch", "jsonReplacerAppend", "jsonReplacerArguments", "jsonRawRoundTrip", "jsonLocked", "jsonInherited"],
    RegExpCaptures: ["regExpDirectional","regExpDirectionalVar","regExpMeasured","regExpReferences",
         "regExpPairKeys","regExpResultProbe","regExpOwnGroups","regExpGroupOrder",
         "regExpMatchSlots","regExpMatchDepth","regExpNamedSeparator","regExpNamedIterator",
         "regExpNameBehind"],
    RegExpUnicode: ["regExpCharacterClasses","regExpUnicodeRows","regExpCaptureReset","regExpFoldClass",
         "regExpFoldEdge","regExpFoldMatrix","regExpFoldIntervals","regExpCaseProbe",
         "regExpCaseTable"],
    AgentJobs: ["asyncAtomicAgent", "asyncAtomicFast", "asyncAtomicExpiry", "asyncAtomicBoundary"],
    TypedStatic: ["typedFromDetach", "typedFromShrink", "typedOfEdit", "typedFromTruncate",
      "typedCtorObject", "typedCtorPop"],
  })) {
    for (const profile of profiles) assert.equal(selectorFor(profile),"test262/Suggest"+name+".lean");
  }
});

test("only the stand-alone selector can use the larger memory allowance", () => {
  assert.equal(memoryLimit(["--run","test262/Suggest.lean"]),"-M4096");
  for (const args of [["test262/Suggest.lean"],["--run","tests/Suggest.lean"],["--run","test262/SuggestDirect.lean"],
      ["--run","test262/SuggestControl.lean"],["--run","test262/SuggestAsync.lean"],["--run","test262/SuggestRegExp.lean"],
      ["--run","test262/SuggestRegExpState.lean"],["--run","test262/SuggestLocale.lean"],
      ["--run","test262/SuggestRegExpCaptures.lean"],["--run","test262/SuggestRegExpUnicode.lean"],
      ["--run","test262/Suggest.lean","input"],["--run","test262/ReplayBasis.lean"],
      ["tests/Check.lean"],["--root=lean","-o","app.olean","lean/App.lean"]]) {
    assert.equal(memoryLimit(args),"-M1300");
  }
});

test("probe accepts only distinct names and never arbitrary paths", () => {
  assert.deepEqual(probeNames("probe/Isolate,stringCaseLegacy"), ["Isolate","stringCaseLegacy"]);
  assert.deepEqual(probeNames("probe/ReplayDynamic,stringPosition"), ["ReplayDynamic", "stringPosition"]);
  for (const arg of ["probe/", "probe/X,Y,X", "probe/x/", "probe/x,y,", "probe/x\n", "screen/x"]) {
    assert.throws(() => probeNames(arg));
  }
});

test("discovery reports every omitted or rerouted profile without assigning credit", () => {
  const files = new Map(["x","y","z"].map(path => [path,{ path }]));
  const targets = { a:["x","y"], b:["z"] };
  const { expected,rows } = selection(files,targets,["b","a"]);
  assert.deepEqual([...rows.keys()],["z","x","y"]);
  assert.deepEqual(compareSuggestions(expected,[["a","x"],["c","z"]]),[
    { path:"z",profile:"b",selected:"c" }, { path:"x",profile:"a",selected:"a" },
    { path:"y",profile:"a",selected:null },
  ]);
  for (const names of [[],["missing"],["a","a"],["constructor"]])
    assert.throws(() => selection(files,targets,names));
  assert.throws(() => selection(files,{ a:["x","other"] },["a"]));
  assert.throws(() => compareSuggestions(expected,[["a","x"],["a","x"]]));
  assert.throws(() => compareSuggestions(expected,[["a","other"]]));
});

test("a difference-only selector is reviewable without changing its target count", () => {
  const targets = { conflict:[], both:["a"] };
  const files = new Map(["a","b"].map(path => [path,{path}]));
  const differences = [{profile:"conflict",files:["b"]},{profile:"both",files:["b"]}];
  const { expected } = selection(files,targets,["conflict","both"],differences);
  assert.deepEqual([...expected],[["b","conflict"],["a","both"]]);
  assert.deepEqual(targets,{conflict:[],both:["a"]});
  assert.throws(() => selection(files,targets,["conflict"]));
  assert.throws(() => selection(files,{},["conflict"],differences));
  assert.throws(() => selection(files,targets,["conflict"],differences.concat(differences)));
});

test("manual selection only accepts a profile in the checkout", () => {
  assert.equal(screenName("screen/StringForm"), "StringForm");
  for (const arg of ["", "screen/../foo", "screen/X\n", "Screen/X", "screen/A.lean", "screen/a/b"]) {
    assert.throws(() => screenName(arg));
  }
});

test("source selection excludes assigned paths and mismatched Script metadata", () => {
  const config = { prefixes: ["test/string/"], flags: [], includes: [] };
  const row = { phase: "positive", flags: [], includes: [], features: [] };
  const files = [{}, {}, { phase: "runtime" }, { flags: ["async"] }, { includes: ["x"] },
    { features: ["cross-realm"] }, { path: "test/string2/x.js" }].map((r,i) => ({ ...row, path: "test/string/" + i + ".js", ...r }));
  assert.deepEqual(screenRows(files, config, new Set([files[0].path])), [files[1]]);
});

test("discovery only builds the transitive selector dependencies", () => {
  const deps = { A: "import B\nimport C", B: "import D", C: "import D", D: "import Lean", E: "" };
  assert.deepEqual(screenImports("import A", k => deps[k]), ["D","B","C","A"]);
  assert.throws(() => screenImports("import X", () => "import X"));
  for (const name of ["ObjectResult","Test262Program","TestNegativeCheck"]) {
    assert.throws(() => screenImports("import A", k => k === "A" ? "import "+name : undefined),
      { message:"missing model module " + name });
  }
});

test("focused probes run the relevant audits including test-only dependencies", () => {
  const files = {
    "test262/Prelude.lean": "import Test262Reflexivity",
    "test262/ReplayNames.lean": "import ReplayBasis\nimport A\nimport B",
    "tests/Names.lean": "import A\nimport B\nimport Helpers\nimport Test262Reflexivity",
    "tests/Extras.lean": "import B",
    "tests/Other.lean": "import C\nimport Test262Reflexivity",
  };
  const modules = { A: "import D", B: "import A", C: "", D: "", Helpers: "import D", Test262Reflexivity: "" };
  const groups = ["Names", "Other", "Extras"].map(name => ({ name }));
  assert.deepEqual(screenBuilds(["Prelude", "ReplayNames"], groups, p => files[p], n => modules[n]), {
    modules: ["Test262Reflexivity", "D", "A", "B", "Helpers"], checks: ["Names", "Extras"],
  });
});

test("the output has one known decision per input and cannot carry proof receipts", () => {
  const rows = [{ path: "x", modes: ["strict"], sha256: "d", audit: 1 }];
  assert.deepEqual(screenOutput(rows, "selected\n"), [{ path: "x", modes: ["strict"], sha256: "d", status: "selected" }]);
  for (const out of ["", "selected", "lex\nlex\n", "proved\n"]) assert.throws(() => screenOutput(rows, out));
});

test("closed routes go to exactly one dedicated selector", () => {
  assert.equal(selectorFor("descriptorSymbol/both"),"test262/SuggestIntegrity.lean");
  const seen = new Set();
  for (const name of ["Direct","Control","RegExp","RegExpState","Locale","FromAsync","Annex","RegExpNames","Functions","Intl","Methods","Resizable","Computed","Species","Eval","Async","Typed",
    "Integrity","DateCases","ProxyCases","StringCalls"]) {
    const file = "test262/Suggest"+name+".lean";
    const text = readFileSync(new URL("../"+file,import.meta.url),"utf8");
    const tags = [...text.matchAll(/\| \["(\w+)"\](?= \|| => do$)/gm)].map(m => m[1]);
    assert.ok(tags.length > 0,file);
    for (const tag of tags) {
      assert.ok(!seen.has(tag),tag);
      seen.add(tag);
      assert.equal(selectorFor(tag),file,tag);
      assert.equal(selectorFor(tag+"/positive"),"test262/Suggest.lean");
    }
  }
  assert.ok(seen.size >= 130);
  for (const kind of ["__proto__","constructor","../file","temporalUnknown","forOfUnknown","annexUnknown","asyncIteratorUnknown"])
    assert.equal(selectorFor(kind),"test262/Suggest.lean");
});

test("async helpers and Script modes select only their own driver", () => {
  const exact = ["asyncNull","asyncPromiseTryArgs","asyncPromiseFinallyConstructor",
    "asyncBindingCompare","asyncPromiseSequence","asyncPromiseOrderCompare"];
  for (const tag of ["async","asyncBindingProperties"])
    for (const mode of ["both","sloppy","strict"]) exact.push(tag + "/" + mode);
  const inputs = exact.map((kind,i) => JSON.stringify(["a"+i,kind,"header","body"]));
  const calls = [];
  const hits = scanCandidates(inputs,(_,args,stdin) => {
    calls.push(args);
    assert.equal(stdin,inputs.join("\n")+"\n");
    return JSON.stringify(["asyncGeneratorBrand","a6"]);
  });
  assert.deepEqual(calls,[["--run","test262/SuggestAsync.lean"]]);
  assert.deepEqual(hits,[["asyncGeneratorBrand","a6"]]);
  for (const tag of ["async","async/both/strict","async/bothx","asyncBindingProperties/onlyStrict",
      "asyncNull/positive","asyncHelper","asyncPromiseOrder","moduleAsyncJSON"])
    assert.equal(selectorFor(tag),"test262/Suggest.lean",tag);
});

test("the property driver covers only complete metadata paths", () => {
  const driver = "test262/SuggestProperties.lean";
  const tags = ["properties","intrinsicVerify/properties","primitiveDescriptor/intrinsicVerify/properties",
    "symbolDescriptor/intrinsicVerify/properties","symbolDescriptor/primitiveDescriptor/intrinsicVerify/properties"];
  const source = readFileSync(new URL("../lean/Test262SelectProperties.lean",import.meta.url),"utf8");
  assert.deepEqual([...source.matchAll(/^    [|] "([^"]+)" => some [(]/gm)].map(m=>m[1]),tags);
  tags.push("accessorSurface","protocolProperty");
  for (const kind of tags) {
    assert.equal(selectorFor(kind),driver,kind);
    assert.notEqual(selectorFor(kind+"/unknown"),driver,kind);
  }
  for (const kind of ["properties/descriptor/both","symbolDescriptor/properties",
      "intrinsicVerify/positive","primitiveDescriptor/symbolDescriptor/intrinsicVerify/properties"])
    assert.notEqual(selectorFor(kind),driver,kind);
  const inputs = tags.map((tag,i)=>JSON.stringify(["file"+i,tag,"header","body"]));
  const calls = [];
  assert.deepEqual(scanCandidates(inputs,(_,args,stdin) => {
    calls.push(args);
    assert.equal(stdin,inputs.join("\n")+"\n");
    return '["properties","file0"]\n["intrinsicVerify","file4"]';
  }),[["properties","file0"],["intrinsicVerify","file4"]]);
  assert.deepEqual(calls,[["--run",driver]]);
});

test("short drivers own only complete grammar and metadata chains", () => {
  for (const tag of ["positive","argumentCalls","classComputed","valueScripts/positive",
    "binary/positive", "binary/classComputed", "binarySloppy/positive", "binarySloppy/classComputed",
    "classComputed/generatorMeta/positive","generatorSyncPromise/classComputed/generatorMeta/positive"]) {
    assert.equal(selectorFor(tag),"test262/SuggestValues.lean");
    assert.equal(selectorFor(tag+"/other"),"test262/Suggest.lean");
  }
  for (const tag of ["sloppy","strict","rawErrors","moduleErrors"]) {
    assert.equal(selectorFor(tag),"test262/SuggestErrors.lean");
    assert.equal(selectorFor(tag+"/both"),"test262/Suggest.lean");
  }
  for (const tag of ["binary/arrayScript","binarySloppy/strict","classComputed/descriptor/other","valueScripts/argumentCalls",
    "generatorSyncPromise/classComputed/generatorMeta/properties","generatorSyncPromise/positive"])
    assert.equal(selectorFor(tag),"test262/Suggest.lean");
});

test("mixed discovery preserves order and rejects cross-selector and duplicate input", () => {
  const input = ["temporalGetter","positive","forOfResize","binary/positive","binary/arrayScript","iteratorBrand","jumpCatch","regExpCursor"]
    .map((kind,i) => JSON.stringify(["s"+i,kind,"",""]));
  const calls = [];
  const hits = scanCandidates(input,(name,args,lines) => {
    const rows = lines.trimEnd().split("\n").map(line => JSON.parse(line));
    calls.push([name,args[1],rows.length]);
    return rows.reverse().filter(([id]) => id !== "s1").map(([id,k]) => JSON.stringify([k,id])).join("\n");
  });
  assert.deepEqual(calls,[["candidates-0","test262/SuggestDirect.lean",3],
    ["candidates-3","test262/SuggestValues.lean",2],["candidates-5","test262/SuggestControl.lean",1],
    ["candidates-6","test262/SuggestRegExp.lean",1],["candidates-7","test262/Suggest.lean",1]]);
  assert.deepEqual(hits.map(h => h[1]),["s0","s2","s3","s4","s5","s6","s7"]);
  assert.throws(() => scanCandidates(input,() => '["positive","s1"]'));
  assert.throws(() => scanCandidates([...input,JSON.stringify(["s0","positive","",""])],() => ""));
});

test("only unresolved descriptors reach general discovery with unchanged inputs", () => {
  const tags = ["intrinsicOwn","intrinsicIntegrity","ownCheck","positive/descriptor/both",
    "arrayScript/descriptor/both","classComputed/descriptor/both","properties/descriptor/both",
    "spread/descriptor/both","classComputed/descriptor/sloppy","positive/descriptor/strict",
    "intrinsicType/arrayScript/descriptor/both/generatorMeta/positive",
    "properties/descriptor/both/generatorMeta/properties","positive/descriptor/other","intrinsicType/positive"];
  const input = tags.map((kind,i) => JSON.stringify(["d"+i,kind,"header "+i,"body\n"+i]));
  const driver = "test262/SuggestDescriptor.lean";
  const general = "test262/Suggest.lean";
  const calls = [];
  const hits = scanCandidates(input,(_,args,lines) => {
    calls.push([args[1],lines]);
    return args[1] === driver ? '["descriptor","d5"]\n["descriptorLine","d0"]\n'
      : '["objectLiteral","d3"]\n["ownCheck","d2"]\n';
  });
  const batch = ids => ids.map(i => input[i]+"\n").join("");
  assert.deepEqual(calls,[[driver,batch([0,1,2,3,4,5,6,7,8,9,10,11])],
    [general,batch([12,13,1,2,3,4,6,7,8,9,10,11])]]);
  assert.deepEqual(hits.map(h => h[1]),["d0","d2","d3","d5"]);
  assert.equal(selectorFor("positive/descriptor/both/generator/both"),driver);
  assert.equal(selectorFor("intrinsicType/positive/descriptor/both/other"),general);
  assert.equal(selectorFor("anything/positive/descriptor/both"),general);
  assert.equal(selectorFor("primitiveProto/positive/descriptor/both/generatorMeta/positive"),driver);
});

test("descriptor matches precede overlapping key and seal probes with one ordered retry", () => {
  const tags = ["intrinsicType/objectLineage","keyOperand","keyOperand","freshSeal",
    "objectCreateHelper/properties/descriptor/both","freshSeal","binary/arrayScript"];
  const inputs = tags.map((tag,i) => JSON.stringify(["p"+i,tag,"header","body "+i]));
  const calls = [];
  const hits = scanCandidates(inputs,(_,args,lines) => {
    const driver = args[1];
    calls.push([driver,lines]);
    if (driver.endsWith("SuggestKeyOperand.lean")) return '["keyOperand","p2"]';
    if (driver.endsWith("SuggestFreshSeal.lean")) return '["freshSeal","p5"]';
    if (driver.endsWith("SuggestDescriptor.lean")) return '["descriptor","p1"]\n["descriptorProperties","p4"]';
    return '["objectLineage","p0"]';
  });
  const batch = ids => ids.map(i => inputs[i]+"\n").join("");
  assert.deepEqual(calls,[
    ["test262/SuggestDescriptor.lean",batch([0,1,2,3,4,5])],
    ["test262/SuggestKeyOperand.lean",batch([2])],
    ["test262/SuggestFreshSeal.lean",batch([3,5])],
    ["test262/Suggest.lean",batch([6,0])],
  ]);
  assert.deepEqual(hits.map(([,id]) => id),["p0","p1","p2","p4","p5"]);
});

test("string searches try the builtin reader first and retry misses with the general reader", () => {
  const input = ["stringSearch/arrayScript","stringGuard/stringSearch/positive",
    "stringSearch/positive"].map((kind,i) => JSON.stringify(["q"+i,kind,"","body"+i]));
  const calls = [];
  const hits = scanCandidates(input,(_,args,lines) => {
    calls.push([args[1],lines]);
    return args[1] === "test262/SuggestBuiltins.lean"
      ? '["stringSearch","q0"]\n["stringSearch","q1"]\n' : '["stringRegExp","q2"]\n';
  });
  assert.deepEqual(calls,[["test262/SuggestBuiltins.lean",input.join("\n")+"\n"],
    ["test262/Suggest.lean",input[2]+"\n"]]);
  assert.deepEqual(hits,[["stringSearch","q0"],["stringSearch","q1"],["stringRegExp","q2"]]);
});

test("only unresolved compound tags continue to the general selector", () => {
  const input = ["keyedBrand/positive","keyedEachStrict","stringGuard/positive",
    "keyedBrand/primitiveProto/positive","positive","stringExotic/positive"]
    .map((kind,i) => JSON.stringify(["t"+i,kind,"header "+i,"body\n"+i]));
  const builtin = "test262/SuggestBuiltins.lean";
  const general = "test262/Suggest.lean";
  const calls = [];
  const hits = scanCandidates(input,(name,args,lines) => {
    calls.push([name,args[1],lines]);
    return args[1] === builtin ? '["keyedBrand","t0"]\n["stringTrimBox","t5"]\n'
      : args[1] === general ? '["primitiveProto","t3"]\n' : '["positive","t4"]\n';
  });
  const batch = ids => ids.map(i => input[i]+"\n").join("");
  assert.deepEqual(calls,[["candidates-0",builtin,batch([0,1,2,3,5])],
    ["candidates-5","test262/SuggestValues.lean",batch([4])],["candidates-6",general,batch([2,3])]]);
  assert.deepEqual(hits.map(h => h[1]),["t0","t3","t4","t5"]);
  assert.throws(() => scanCandidates(input,() => '["keyedBrand","t0"]'),/unexpected or repeated/);
  assert.equal(selectorFor("keyedBrandish/positive"),general);
  assert.equal(selectorFor("keyedBrand"),general);
  assert.equal(selectorFor("keyedBrand/positive"),builtin);
  assert.equal(selectorFor("methodTraits/stringGuard/positive"),builtin);
  assert.equal(memoryLimit(["--run",builtin]),"-M1300");
});

test("a suggestion probe builds shared imports once and defers the general pass", async () => {
  const sources = new Map([["Root","import Std"],["Side","import Root"],
    ["Direct","import Side"],["Builtin","import Root"],["Fallback","import Side\nimport Builtin"]]);
  const drivers = new Map([["test262/SuggestDirect.lean","import Direct"],
    ["test262/SuggestBuiltins.lean","import Builtin"],["test262/Suggest.lean","import Fallback"]]);
  const rows = ["temporalOptions","keyedBrand/positive"].map((kind,i) =>
    JSON.stringify(["s"+i,kind,"header","body"]));
  for (const handled of [true,false]) {
    const calls = [], built = [], events = [];
    const result = await selectWithImports(selectorPasses(rows),2,{
      driver:name => drivers.get(name), source:name => sources.get(name),
      compile:name => { built.push(name); },
      progress(phase,stage,done) { events.push([stage.name,phase,done]); },
      lean(_,args) {
        calls.push(args[1]);
        if (args[1].endsWith("Direct.lean")) return '["temporalOptions","s0"]';
        if (args[1].endsWith("Builtins.lean")) return handled ? '["keyedTable","s1"]' : "";
        return '["positive","s1"]';
      },
    });
    assert.deepEqual(built,["Root","Side","Direct","Builtin",...(handled ? [] : ["Fallback"])]);
    assert.deepEqual(result.stages.map(stage => stage.reused),handled ? [0,1] : [0,1,3]);
    assert.deepEqual(result.stages.map(stage => stage.name),calls);
    assert.deepEqual(events,result.stages.flatMap(({name,compiled}) =>
      [[name,"imports",0],[name,"select",compiled],[name,"complete",compiled]]));
    assert.deepEqual(result.hits,[["temporalOptions","s0"],[handled ? "keyedTable" : "positive","s1"]]);
  }
  let selected = false;
  await assert.rejects(selectWithImports(selectorPasses(rows),2,{
    driver:name => drivers.get(name), source:name => sources.get(name),
    compile:name => { if (name === "Side") throw Error("build stopped"); },
    lean() { selected = true; return ""; },
  }),/build stopped/);
  assert.equal(selected,false);
});

test("dictionary proof selection leaves the observed target list empty", () => {
  const profile = "promiseDictionarySurface";
  const targets = {[profile]:[]};
  const paths = ["allKeyed","allSettledKeyed"].flatMap(name =>
    ["extensible.js","proto.js"].map(file => "test/built-ins/Promise/"+name+"/"+file));
  const files = new Map(paths.map(path => [path,{path}]));
  const {expected} = selection(files,targets,[profile]);
  assert.deepEqual([...expected.keys()].sort(),[...paths].sort());
  assert.deepEqual([...expected.values()],paths.map(() => profile));
  assert.deepEqual(targets[profile],[]);
  files.delete(paths[0]);
  assert.throws(() => selection(files,targets,[profile]));
});
