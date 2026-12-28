import assert from "node:assert/strict";
import test from "node:test";
import { readFileSync } from "node:fs";
import { signatures, generate, slotChecks } from "./intl-api.mjs";
import { route } from "./check.mjs";

const heading = (section, text) => '<h1><span class="secnum">'+section+'</span> '+text+'</h1>';
const ref = heading("8.2.1","Intl.NumberFormat ( . . . )");
const fn = heading("8.3.1","Intl.supportedValuesOf ( <var>key</var> )");
const ctor = heading("16.1.1","Intl.NumberFormat ( [ <var>locales</var> [ , <var>options</var> ] ] )");
const method = heading("16.3.1","Intl.NumberFormat.prototype.formatRange ( <var>start</var>, <var>end</var> )");
const staticMethod = heading("16.2.1","Intl.NumberFormat.supportedLocalesOf ( locales [ , options ] )");
const get = heading("16.3.2","get Intl.NumberFormat.prototype.format");
const source = ref+fn+ctor+staticMethod+method+get;

test("ECMA-402 signatures distinguish optional arguments, static methods and accessors", () => {
  const extra = heading("16.3.3","Intl.NumberFormat.prototype.constructor")+
    heading("16.3.4","Intl.NumberFormat.prototype [ %Symbol.toStringTag% ]");
  assert.deepEqual(signatures(source+extra),{
    ctors:[[["Intl"],"NumberFormat",0]],
    methods:[[["Intl"],"supportedValuesOf",1],[["Intl","NumberFormat"],"supportedLocalesOf",1],
      [["Intl","NumberFormat","prototype"],"formatRange",2]],
    getters:[["NumberFormat","format"]],
  });
  for (const s of [ref+source,source+get,source+method,source.replace(ref,""),
    source.replace("start</var>","...start</var>"),source.replace("prototype.formatRange","a.formatRange"),
    source.replace("get Intl.","get Intl.Other."),source.replace("get Intl.","Intl.")])
    assert.throws(() => signatures(s));
  assert.throws(() => generate(source));
});

test("the committed Intl catalogue has distinct namespace, method and getter entries", () => {
  const lean = readFileSync(new URL("../lean/Test262IntlAPI.lean",import.meta.url),"utf8");
  const keys = new Set();
  const [ctors,methods] = lean.split("def getters")[0].split("def methods");
  function register(owner,key) {
    const name = [...owner,key].join(".");
    assert.ok(!keys.has(name),name);
    keys.add(name);
  }
  for (const [s,n] of [[ctors,10],[methods,46]]) {
    const all = [...s.matchAll(/⟨(\[[^\]]+\]),"(\w+)","(\w+)",(\d+)⟩/g)];
    assert.equal(all.length,n);
    for (const [,path,key,name] of all) {
      assert.equal(key,name);
      register(JSON.parse(path),key);
    }
  }
  for (const [,family,list] of lean.split("def getters")[1].split("def immediate")[0].matchAll(/\| "(\w+)" => (\[.+\])/g)) {
    assert.ok(keys.has("Intl."+family));
    for (const key of JSON.parse(list)) register(["Intl",family,"prototype"],key);
  }
  assert.equal(keys.size,71);
});

test("an internal slot must be checked on the original receiver before any user effects", () => {
  const start = heading("15.3.8","get Intl.Locale.prototype.language");
  const first = "Let loc be the this value.Perform ?&nbsp;RequireInternalSlot(loc, [[InitializedLocale]]).";
  const html = start+"<emu-alg>"+first+"Return loc.</emu-alg></emu-clause>";
  const sig = {methods:[],getters:[["Locale","language"]]};
  assert.deepEqual(slotChecks(html,sig),{immediate:[["Locale","language"]],unwrap:[]});
  for (const changed of [html+html,"",html.replace("Perform","Read x.name.Perform"),
    html.replace("Slot(loc","Slot(x"),html.replace("InitializedLocale","InitializedListFormat")])
    assert.throws(() => slotChecks(changed,sig));
});

test("Intl property checks require a fresh Script with the property helper", () => {
  const row = { path:"test/intl402/Locale/prototype/toStringTag/example.js", phase:"positive",
    harness:["assert.js","sta.js","propertyHelper.js"],modes:["sloppy","strict"],type:null,
    features:["Intl.Locale","Symbol.toStringTag"],includes:["propertyHelper.js"],flags:[] };
  route(row,"intlSurface");
  for (const edit of [{phase:"runtime"},{includes:[]},{harness:[]},{modes:["sloppy"]},{flags:["module"]},{features:["Temporal"]},
    {path:"test/intl402/Other/one.js"}]) assert.throws(() => route({...row,...edit},"intlSurface"));
});
