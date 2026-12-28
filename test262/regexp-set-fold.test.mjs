import assert from "node:assert/strict";
import { test } from "node:test";
import { createContext, constants, Script } from "node:vm";
import {
  regExpSetFoldPath, regExpSetFoldPaths, regExpSetFoldMessage,
  validateRegExpSetFold, observeRegExpSetFold,
  regExpSetFoldControls, observeRegExpSetFoldControl,
} from "./regexp-set-fold.mjs";

const name = "ascii_omission";
const source = String.raw`assert.sameValue(/\P{ASCII}/iv.test("K"),false);`;
const message = "Expected SameValue(«true», «false») to be true";
const reversed = String.raw`assert.sameValue(/\P{ASCII}/iv.test("ſ"),true);`;
const row = {
  path: "test/built-ins/RegExp/unicodeSets/character-class-complement-ignorecase.js",
  sha256: "be821f75930618b247aef99b95f2953054ccbac49912f33850c49edb3cbbb847",
  phase: "positive", type: null, modes: ["sloppy","strict"], flags: [],
  features: ["regexp-v-flag"], includes: [], harness: ["assert.js","sta.js"]
};

// The fake realm reports the exception and method trace independently.
// No native result or copy of a Test262 Script is used as an oracle.
function mock({actual=true, input="K", flags="iv", changed=false, error=message,
  extra=false, replaced=false, foreign=false} = {}) {
  const ctx = createContext(constants.DONT_CONTEXTIFY);
  new Script("class Test262Error extends Error {}").runInContext(ctx);
  const ctor = new Script("Test262Error").runInContext(ctx);
  const proto = ctx.RegExp.prototype;
  proto.test = function () {
    if (changed) this.lastIndex++;
    return actual;
  };
  const before = Object.getOwnPropertyDescriptor(proto,"test");
  const run = () => {
    const receiver = {flags,lastIndex:0};
    const result = proto.test.call(receiver,input);
    if (extra) proto.test.call(receiver,input);
    if (replaced) proto.test = () => result;
    if (error !== null) throw foreign ? new Error(error) : new ctor(error);
  };
  return { ctx, run, restored: () =>
    assert.deepEqual(Object.getOwnPropertyDescriptor(proto,"test"),before) };
}

test("Fold disagreement metadata and digests are exact", () => {
  assert.deepEqual(regExpSetFoldPaths,[...new Set(regExpSetFoldPaths)].sort());
  assert.equal(regExpSetFoldPaths.length,4);
  assert.equal(regExpSetFoldPath(row.path),true);
  assert.equal(regExpSetFoldPath(row.path + "x"),false);
  assert.equal(regExpSetFoldMessage(row.path),
    "U+017F LATIN SMALL LETTER LONG S folds to s " + message);
  assert.equal(regExpSetFoldMessage(row.path + "x"),undefined);
  validateRegExpSetFold(row);
  for (const edit of [{sha256:"0".repeat(64)},{flags:["onlyStrict"]},{modes:["strict"]},
    {phase:"parse"},{type:"SyntaxError"},{features:[]},{includes:["other.js"]},
    {harness:["sta.js"]},{path:regExpSetFoldPaths[1]}]) {
    assert.throws(() => validateRegExpSetFold({...row,...edit}));
  }
  let calls = 0;
  assert.throws(() => observeRegExpSetFold(row,"",() => ++calls));
  assert.equal(calls,0);
});

test("The two directions of disagreement leave the native descriptor restored", () => {
  const a = mock();
  observeRegExpSetFoldControl(name,source,"true",a.ctx,a.run);
  a.restored();
  const b = mock({input:"ſ",error:null});
  observeRegExpSetFoldControl("bad_early",reversed,"false",b.ctx,b.run);
  b.restored();
});

test("The observed trace is required in addition to the exception text", () => {
  for (const corruption of [{actual:false},{input:"K"},{flags:"v"},{changed:true},
    {error:null},{error:message+"!"},{extra:true},{replaced:true},{foreign:true}]) {
    const {ctx,run,restored} = mock(corruption);
    assert.throws(() => observeRegExpSetFoldControl(name,source,"true",ctx,run));
    restored();
  }
});

test("Changing the proof polarity, source, ID or control group is rejected", () => {
  const {ctx,run,restored} = mock();
  for (const fields of [[name,source,"false"],[name,source + " ","true"],
    [name+"_",source,"true"],[name,reversed,"true"]]) {
    assert.throws(() => observeRegExpSetFoldControl(...fields,ctx,run));
    restored();
  }
  const one = [null,name,source,"true"];
  assert.throws(() => regExpSetFoldControls("Test262RegExpSetFoldAscii",Array(6).fill(one)));
  assert.throws(() => regExpSetFoldControls("Test262RegExpSetFoldQuoted",[]));
});
