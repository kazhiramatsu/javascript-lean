import assert from "node:assert/strict";
import test from "node:test";
import { checkRegExpPairRun, regExpPairDiagnostic, regExpPairEdition,
  validateRegExpPairEdition, observeRegExpPairEdition } from "./regexp-pair-edition.mjs";

const root = "test/built-ins/RegExp/prototype/exec/";
const profile = "regExpPairEditionArray";
const row = { path: root + "v-lastindex-mid-surrogate-indices.js", phase:"positive", type:null,
  includes:["compareArray.js"], harness:["assert.js","sta.js","compareArray.js"], flags:[],
  features:["regexp-match-indices","regexp-v-flag"], modes:["sloppy","strict"] };

test("pair diagnostics bind the exact metadata and source bytes",() => {
  assert.equal(validateRegExpPairEdition(row,profile),"dgv");
  assert.ok(regExpPairEdition(profile));
  assert.ok(!regExpPairEdition("regExpPairEditionTest"));
  assert.equal(regExpPairDiagnostic(row.path + ".js"),undefined);
  assert.throws(() => validateRegExpPairEdition(row,"regExpPairEdition"));
  for (const patch of [{ path:row.path.replace("v-","u-") },{ includes:[] },{ harness:[] },
    { features:["regexp-v-flag"] },{ phase:"negative" },{ flags:["onlyStrict"] },{ modes:["strict"] }]) {
    assert.throws(() => validateRegExpPairEdition({...row,...patch},profile));
  }
  assert.throws(() => observeRegExpPairEdition([{profile,row:{...row,sha256:"wrong"},source:""}],new Map()));
});

// A synthetic callable allows both execution rules to be tested on a
// single host. No native regular expression operation selects a branch.
function mock(flags,edition,change = "") {
  const old = edition === "es2025", d = flags.startsWith("d");
  const ctx = { Array, Test262Error: class extends Error {}, re2:undefined, str2:undefined, result2:undefined };
  ctx.RegExp = class {
    flags = flags;
    source = d ? "(.)" : ".";
    lastIndex = 1;
    exec(s) {
      const start = old ? 1 : s.length - 2;
      this.lastIndex = s.length;
      const a = [s.slice(start)];
      if (d) a.push(s);
      Object.assign(a,{ index:start,input:s,groups:undefined });
      if (d) {
        const whole = [start,2], capture = [0,2];
        if (change === "bad capture") capture[0] = 1;
        a.indices = Object.assign([whole,change === "alias" ? whole : capture],{groups:undefined});
      }
      return a;
    }
  };
  ctx.assert = {
    notSameValue(a,b) { assert.notEqual(a,b); },
    sameValue(a,b) {
      if (a === b) return;
      const prefix = d ? "" : "match is the whole pair ";
      const msg = prefix + "Expected SameValue(«" + JSON.stringify(a) + "», «" + JSON.stringify(b) + "») to be true";
      if (change === "class") throw new Error(msg);
      throw new ctx.Test262Error(msg + (change === "message" ? "!" : ""));
    },
    compareArray(a,b) { assert.deepEqual(a,b); },
  };
  const invoke = () => {
    for (const suffix of flags === "gu" ? ["","2"] : [""]) {
      const s = ctx["str"+suffix] = suffix ? "😀😁" : "😀";
      const re = ctx["re"+suffix] = new ctx.RegExp();
      re.lastIndex = change === "cursor" ? 0 : s.length - 1;
      const a = ctx["result"+suffix] = re.exec(s);
      if (change === "extra") re.exec(s);
      if (change !== "missing") ctx.assert.notSameValue(a,null);
      if (!d) ctx.assert.sameValue(a[0],s.slice(-2));
      ctx.assert.sameValue(a.index,s.length - 2);
      if (d) {
        ctx.assert.sameValue(a.indices.length,2);
        ctx.assert.compareArray(a.indices[0],[0,2]);
        ctx.assert.compareArray(a.indices[change === "order" ? 0 : 1],[0,2]);
      } else ctx.assert.sameValue(re.lastIndex,s.length);
      if (change === "mutated") a.index++;
    }
  };
  return { ctx,invoke };
}

function descriptors(ctx) {
  return [Object.getOwnPropertyDescriptors(ctx.RegExp.prototype),Object.getOwnPropertyDescriptors(ctx.assert)];
}

test("both rules preserve original descriptors on success and expected failure",() => {
  for (const flags of ["gu","uy","dgu","dgv"]) {
    for (const edition of ["es2025","tc39_4111"]) {
      const {ctx,invoke} = mock(flags,edition);
      const before = descriptors(ctx);
      checkRegExpPairRun(ctx,invoke,flags,edition,true);
      assert.deepEqual(descriptors(ctx),before);
    }
  }
});

test("event, identity, index and exception changes are detected and restored",() => {
  for (const change of ["bad capture","alias","missing","extra","order","cursor","mutated","class","message"]) {
    const edition = ["class","message"].includes(change) ? "es2025" : "tc39_4111";
    const {ctx,invoke} = mock("dgu",edition,change);
    const before = descriptors(ctx);
    assert.throws(() => checkRegExpPairRun(ctx,invoke,"dgu",edition,true),change);
    assert.deepEqual(descriptors(ctx),before,change);
  }
  const {ctx,invoke} = mock("dgu","tc39_4111","alias");
  assert.throws(() => checkRegExpPairRun(ctx,invoke,"dgu","tc39_4111",false));
});

test("partial installation, replacement and an unexpected throw never leave a wrapper",() => {
  const flags = "uy", edition = "tc39_4111";
  const {ctx} = mock(flags,edition);
  for (const call of [() => { ctx.assert.sameValue = null; },
    () => Object.defineProperty(ctx.assert,"sameValue",{enumerable:false}),
    () => { throw new Error("stop"); }]) {
    const before = descriptors(ctx);
    assert.throws(() => checkRegExpPairRun(ctx,call,flags,edition,true));
    assert.deepEqual(descriptors(ctx),before);
  }
  Object.defineProperty(ctx.assert,"sameValue",{writable:false,configurable:false});
  const before = descriptors(ctx);
  assert.throws(() => checkRegExpPairRun(ctx,() => {},flags,edition,true),TypeError);
  assert.deepEqual(descriptors(ctx),before);
});
