import assert from "node:assert/strict";
import test from "node:test";
import { sha256 } from "./inventory.mjs";
import { checkScriptResults, compareScripts, partitionScripts } from "./script-workers.mjs";
import { ordinaryScript, summarizeComparisons } from "./check.mjs";

function script(i,source = "if (++globalThis.count !== 1) throw new Error('realm reused')",extra = {}) {
  return { source,profile:"positive",row:{ path:"test/language/example-" + i + ".js",
    sha256:sha256(source),features:[],flags:[],harness:["state.js"],modes:["sloppy","strict"],
    phase:"positive",type:null,includes:[],...extra } };
}
const harness = new Map([["state.js","globalThis.count = 0;"]]);
const scripts = Array.from({length:7},(_,i) => script(i));

test("partitions keep modes and order within each independent Script assignment", () => {
  const slices = partitionScripts(scripts,3);
  assert.deepEqual(slices,[[scripts[0],scripts[3],scripts[6]],[scripts[1],scripts[4]],[scripts[2],scripts[5]]]);
  assert.deepEqual(partitionScripts([],3),[]);
  assert.deepEqual(partitionScripts([scripts[0]],3),[[scripts[0]]]);
  for (const n of [0,4,1.5]) assert.throws(() => partitionScripts(scripts,n),/invalid Script/);
  for (const flags of [["module"],["async"],["module","async"]])
    assert.equal(ordinaryScript(script(8,"",{flags})),false);
  assert.equal(ordinaryScript(script(8)),true);
});

test("every Script report matches path, profile, digest, mode order and exact result count", () => {
  const results = scripts.map(({row,profile}) => [row.path,profile,row.sha256,row.modes,row.modes.length]);
  assert.equal(checkScriptResults(scripts,results),14);
  for (const bad of [results.slice(1),results.toReversed(),results.with(1,results[0]),
    ...["other.js","raw","bad",["strict","sloppy"],1].map((v,i) => results.with(0,results[0].with(i,v)))])
    assert.throws(() => checkScriptResults(scripts,bad),/Script/);
});

test("distributed and serial comparisons include all language-sensitive casing checks", () => {
  const item = (profile,path,modes) => ({profile,row:{path,modes,flags:[]}});
  const both = ["sloppy","strict"];
  const prefix = "test/built-ins/String/prototype/";
  const cases = [
    item("stringLocaleLegacy",prefix+"toLocaleLowerCase/example.js",both),
    item("stringLocaleUnicode",prefix+"toLocaleLowerCase/Final_Sigma_U180E.js",both),
    item("stringLocaleUnicode",prefix+"toLocaleUpperCase/supplementary_plane.js",["strict"]),
    item("temporalGregorian","test/intl402/Temporal/PlainDate/prototype/era/basic.js",both),
  ];
  const ordinary = cases.filter(ordinaryScript);
  assert.equal(ordinary.length,3);
  const timing = {observations:5,files:3,workerMs:[1,2]};
  const serial = summarizeComparisons(cases,{observations:7});
  const parallel = summarizeComparisons(cases,{observations:2},timing);
  assert.deepEqual(parallel,{...serial,scriptTiming:timing});
  const common = {locale:"en-US",unicode:process.versions.unicode};
  assert.deepEqual(parallel.localeASCII,{...common,files:1,variants:2,lower:15,upper:15});
  assert.deepEqual(parallel.localeUnicode,{...common,files:2,variants:3,lower:12,upper:40});
  assert.throws(() => summarizeComparisons(cases,{observations:2},{...timing,observations:4}),
    /incomplete Script observations/);
});

test("worker isolates run the original positive, parse and runtime checks in fresh realms", async () => {
  const positive = "if (globalThis.seen || ++globalThis.count !== 1) throw new Error(); globalThis.seen = true;";
  const result = await compareScripts([script(0,positive),script(1,positive),
    script(2,"const = 0;",{phase:"parse",type:"SyntaxError"}),
    script(3,"null.x;",{phase:"runtime",type:"TypeError"})],harness,2);
  assert.equal(result.files,4);
  assert.equal(result.observations,8);
  assert.equal(result.workerMs.length,2);
  assert.deepEqual(await compareScripts([],harness),{files:0,observations:0,workerMs:[]});
});

test("a bad digest, a specialized case or a failed comparison rejects the whole assignment", async () => {
  const bad = [
    [{...script(8),source:""}, /example-8/],
    [script(9,"",{flags:["async"]}), /specialized observation/],
    [script(10,"throw new Error('wrong');"), /Script failed.*example-10/]
  ];
  for (const [input,why] of bad)
    await assert.rejects(compareScripts([scripts[0],input],harness,1),why);
});
