// ECMA-262 (2025) §§22.2.2.7.1 and 22.2.2.9.4–6. V8 in the
// pinned Node build fails the first assertion in each Script.
// A changed result must trigger review even if the engine has improved.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const root = "test/built-ins/RegExp/unicodeSets/";
const difference = (actual,expected) =>
  "Expected SameValue(«" + actual + "», «" + expected + "») to be true";

const probes = new Map([
  ["character-class-complement-ignorecase",
    "be821f75930618b247aef99b95f2953054ccbac49912f33850c49edb3cbbb847", "ſ", true,
    "U+017F LATIN SMALL LETTER LONG S folds to s"],
  ["class-string-disjunction-ignorecase",
    "d51292ccbd3c553d371555d34296e30b9610b3f86c1fec96b9bda107d38191c6", "A", false,
    "A folds to a"],
  ["property-escape-complement-ignorecase",
    "9f10830ee24440d7dbf5a72326c85ee888578ff59a76014df7ed5c02692fe054", "ſ", true,
    "U+017F LATIN SMALL LETTER LONG S folds to s"],
  ["property-escape-ignorecase-simple-case-folding",
    "0d02c5b9732aa7017bebc86d2d37860b7737ac5ac88ee0a524d025d084566b2b", "ſ", false,
    "U+017F LATIN SMALL LETTER LONG S folds to s"],
].map(([name,hash,input,actual,note]) => [root + name + ".js",
  { hash, input, actual, flags: "iv", message: note + " " + difference(actual,!actual) }]));

export const regExpSetFoldPaths = Object.freeze([...probes.keys()]);
export const regExpSetFoldPath = path => probes.has(path);
export const regExpSetFoldMessage = path => probes.get(path)?.message;

export function validateRegExpSetFold(row) {
  const probe = probes.get(row.path);
  assert.ok(probe,row.path);
  assert.equal(row.sha256,probe.hash,row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["regexp-v-flag"],[],["assert.js","sta.js"]],row.path);
}

function verdict(error,run,message,name) {
  if (message === null) assert.doesNotThrow(run,name);
  else assert.throws(run, e => e?.constructor === error && e instanceof error &&
    e.message === message,name);
}

// Observe the subject, effective flags, state and native boolean.
// The wrapper delegates once to the same realm's original test method.
// The untouched run of the real Script uses a separate fresh realm.
function trace(ctx,run,probe,name) {
  const { proto, error } = new Script("({ proto:RegExp.prototype, error:Test262Error })")
    .runInContext(ctx,{timeout:1000});
  const events = [];
  const before = Object.getOwnPropertyDescriptor(proto,"test");
  const wrapped = new Proxy(before.value,{
    apply(fn,self,args) {
      const index = self.lastIndex;
      const value = Reflect.apply(fn,self,args);
      events.push([self.flags,args.length,args[0],index,value,self.lastIndex]);
      return value;
    }
  });
  const installed = { ...before, value:wrapped };
  Object.defineProperty(proto,"test",installed);
  try {
    verdict(error,run,probe.message,name);
    assert.deepEqual(events,[[probe.flags,1,probe.input,0,probe.actual,0]],name);
  } finally {
    const after = Object.getOwnPropertyDescriptor(proto,"test");
    Object.defineProperty(proto,"test",before);
    assert.deepEqual(after,installed,name);
    assert.deepEqual(Object.getOwnPropertyDescriptor(proto,"test"),before,name);
  }
}

export function observeRegExpSetFold(row,source,fresh) {
  validateRegExpSetFold(row);
  const probe = probes.get(row.path);
  assert.equal(createHash("sha256").update(source).digest("hex"),probe.hash,row.path);
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    const name = row.path + " " + mode;
    const test = new Script(text,{filename:row.path});
    const ctx = fresh(), extra = fresh();
    assert.notEqual(ctx,extra,name);
    const error = new Script("Test262Error").runInContext(ctx,{timeout:1000});
    verdict(error,() => test.runInContext(ctx,{timeout:1000}),probe.message,name);
    trace(extra,() => test.runInContext(extra,{timeout:1000}),probe,name);
  }
  return row.modes.length;
}

// The Lean verdict and observed native boolean are separate pins.
// Every control is bound to its source string and module.
const controls = new Map([
  ["ascii_omission",String.raw`assert.sameValue(/\P{ASCII}/iv.test("K"),false);`,true,true],
  ["ascii_upper",String.raw`assert.sameValue(/[\p{gc=Lu}&&a]/iv.test("A"),true);`,true,true],
  ["ascii_extra",String.raw`assert.sameValue(/[^\p{ASCII}]/vi.test("AÉ"),true);`,true,true],
  ["ascii_folded",String.raw`assert.sameValue(/[\p{ASCII}&&\q{K}]/iv.test("K"),true);`,true,false],
  ["ascii_distinct",String.raw`assert.sameValue(/\p{ASCII}/v.test("ſ"),false);`,true,false],
  ["ascii_subtract",String.raw`assert.sameValue(/[\p{Any}--\p{ASCII}]/iv.test("é"),true);`,true,true],
  ["quoted_equal",String.raw`assert.sameValue(/^[\q{SK}--\q{ſK}]$/vi.test("ſk"),false);`,true,false],
  ["quoted_different",String.raw`assert(/^[\q{sk}--\q{ſK}]$/v.test("sk"));`,true,true],
  ["quoted_union",String.raw`assert(/[\q{SS}\q{éK}]/iv.test("?ÉK"),"word");`,true,true],
  ["quoted_upper",String.raw`assert(/[\p{gc=Lu}&&\q{é}]/iv.test("é"));`,true,true],
  ["quoted_intersection",String.raw`assert(/^[\q{SK}&&\q{ſK}]$/iv.test("sK"));`,true,true],
  ["quoted_suffix",String.raw`assert.sameValue(/^[\q{abc}]$/vi.test("abc!"),false);`,true,false],
  ["bad_early",String.raw`assert.sameValue(/\P{ASCII}/iv.test("ſ"),true);`,false,true],
  ["bad_invert",String.raw`assert.sameValue(/[^\q{K}]/iv.test("k"),true);`,false,false],
  ["bad_ungrouped",String.raw`assert.sameValue(/^[\q{sk}]$/iv.test("Xsk"),true);`,false,false],
  ["bad_inner",String.raw`assert(/[\q{SS}&&\q{ſA}]/iv.test("ſA"));`,false,false],
  ["bad_missing_i",String.raw`assert(/[\p{gc=Lu}&&k]/v.test("k"));`,false,false],
  ["bad_missing_v",String.raw`assert.sameValue(/[\p{Any}--\q{K}]/v.test("k"),false);`,false,true],
].map(([id,source,valid,actual]) => {
  const match = /^(assert(?:\.sameValue)?)\(\/.+\/(iv|vi|v)\.test\("([^"]+)"\)(?:,(true|false|"word"))?\);$/.exec(source);
  assert.ok(match,id);
  const [,call,options,input,want] = match;
  const flags = options === "v" ? "v" : "iv";
  const direct = call === "assert";
  assert.ok(direct ? !want || want === '"word"' : want === "true" || want === "false",id);
  const message = direct ? actual ? null : want ? "word" : "Expected true but got false" :
    actual === (want === "true") ? null : difference(actual,!actual);
  const group = id.split("_")[0];
  const file = "Test262RegExpSetFold" + group[0].toUpperCase() + group.slice(1);
  return [id,{file,source,valid:String(valid),flags,input,actual,message}];
}));

function control(id,source,valid) {
  const probe = controls.get(id);
  assert.ok(probe,id);
  assert.equal(source,probe.source,id);
  assert.equal(valid,probe.valid,id);
  return probe;
}

export function regExpSetFoldControls(file,cases) {
  const order = [...controls].filter(([,c]) => c.file === file).map(([id]) => id);
  assert.equal(order.length,6,file);
  assert.deepEqual(cases.map(([,id]) => id),order,file);
  return cases.map(([,id,source,valid]) => {
    assert.equal(control(id,source,valid).file,file,id);
    return [null,id,"setFold",source,valid];
  });
}

export function observeRegExpSetFoldControl(id,source,valid,ctx,run) {
  trace(ctx,run,control(id,source,valid),id);
}

// ECMA-262 UnicodeSets folding happens before set operations. Positive
// and negative controls distinguish complement timing from a missing
// case equivalence. No capability probe changes the proof selector.
export function regExpSetFoldCapabilities() {
  return {
    ascii: ["s","S","ſ","K","k","É","é"].map(s => [
      /\p{ASCII}/iv.test(s), /\P{ASCII}/iv.test(s), /[^\p{ASCII}]/iv.test(s),
    ]),
    quoted: [
      /[\q{a}]/iv.test("A"), /[^\q{a}]/iv.test("A"),
      /[\p{Any}--\q{K}]/iv.test("k"), /[\p{ASCII}&&\q{K}]/iv.test("k"),
      /^[\q{sk}--\q{ſK}]$/iv.test("sk"), /^[\q{SK}&&\q{ſK}]$/iv.test("sk"),
      /^[\q{sk}--\q{ſK}]$/v.test("sk"),
    ],
    controls: {
      ascii_omission: /\P{ASCII}/iv.test("K"),
      ascii_upper: /[\p{gc=Lu}&&a]/iv.test("A"),
      ascii_extra: /[^\p{ASCII}]/vi.test("AÉ"),
      ascii_folded: /[\p{ASCII}&&\q{K}]/iv.test("K"),
      ascii_distinct: /\p{ASCII}/v.test("ſ"),
      ascii_subtract: /[\p{Any}--\p{ASCII}]/iv.test("é"),
      quoted_equal: /^[\q{SK}--\q{ſK}]$/vi.test("ſk"),
      quoted_different: /^[\q{sk}--\q{ſK}]$/v.test("sk"),
      quoted_union: /[\q{SS}\q{éK}]/iv.test("?ÉK"),
      quoted_upper: /[\p{gc=Lu}&&\q{é}]/iv.test("é"),
      quoted_intersection: /^[\q{SK}&&\q{ſK}]$/iv.test("sK"),
      quoted_suffix: /^[\q{abc}]$/vi.test("abc!"),
      bad_early: /\P{ASCII}/iv.test("ſ"),
      bad_invert: /[^\q{K}]/iv.test("k"),
      bad_ungrouped: /^[\q{sk}]$/iv.test("Xsk"),
      bad_inner: /[\q{SS}&&\q{ſA}]/iv.test("ſA"),
      bad_missing_i: /[\p{gc=Lu}&&k]/v.test("k"),
      bad_missing_v: /[\p{Any}--\q{K}]/v.test("k"),
    },
  };
}
