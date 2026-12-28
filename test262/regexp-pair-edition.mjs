// ECMA-262 (2025) §22.2.7.2 retains the requested trailing unit.
// tc39/ecma262#4111 resets the start to the corresponding leading unit.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";

const root = "test/built-ins/RegExp/prototype/exec/";
const entries = new Map([
  ["u-lastindex-mid-surrogate.js","gu"],
  ["u-lastindex-mid-surrogate-sticky.js","uy"],
  ["u-lastindex-mid-surrogate-indices.js","dgu"],
  ["v-lastindex-mid-surrogate-indices.js","dgv"],
].map(([file,flags]) => [root + file,flags]));
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

// Pin once per mode of RegExpBuiltinExec. Never select a rule by
// observing which assertions happened to pass on the tested engine.
const pins = { gu: "tc39_4111", uy: "tc39_4111", dgu: "tc39_4111", dgv: "tc39_4111" };
export const regExpPairEdition = p => p === "regExpPairEdition" || p === "regExpPairEditionArray";

export function regExpPairDiagnostic(path) {
  const flags = entries.get(path);
  if (!flags) return undefined;
  return pins[flags] === "es2025"
    ? "Trailing surrogate as the start of match 0 (ES2025)"
    : "Whole surrogate pair as match 0 (TC39 #4111)";
}

export function validateRegExpPairEdition(row, profile) {
  const flags = entries.get(row.path);
  assert.ok(flags,row.path);
  const d = flags.startsWith("d"), extra = d ? ["compareArray.js"] : [];
  const features = d ? ["regexp-match-indices"] : [];
  if (flags.includes("v")) features.push("regexp-v-flag");
  assert.equal(profile,d ? "regExpPairEditionArray" : "regExpPairEdition",row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,extra,["assert.js","sta.js",...extra]],row.path);
  return flags;
}

// Self-contained and serializable into the separate VM capability
// probe. This describes the engine and cannot earn a receipt.
export function regExpPairCapabilities() {
  const units = s => s == null ? null : s.split("").map(c => c.charCodeAt(0));
  return ["gu","gu","uy","dgu","dgv"].map((flags,i) => {
    const re = new RegExp(flags.startsWith("d") ? "(.)" : ".",flags);
    const at = i === 1 ? 3 : 1;
    re.lastIndex = at;
    const m = re.exec(i === 1 ? "😀😁" : "😀");
    return { flags,at,start:m?.index ?? null,lastIndex:re.lastIndex,
      whole:units(m?.[0]),capture:units(m?.[1]),indices:m?.indices?.map(p => [...p]) ?? null };
  });
}

function own(object,key) {
  const d = Object.getOwnPropertyDescriptor(object,key);
  assert.ok(d && Object.hasOwn(d,"value"),String(key));
  return d.value;
}

function verifyArray(ctx,a,keys) {
  assert.ok(Array.isArray(a));
  assert.equal(Object.getPrototypeOf(a),ctx.Array.prototype);
  assert.deepEqual(Reflect.ownKeys(a),keys);
}

function pair(ctx,a) {
  verifyArray(ctx,a,["0","1","length"]);
  assert.equal(a.length,2);
  return [own(a,0),own(a,1)];
}

// Check the ordinary result and every populated pair independently
// of the assertion that caused the Script to terminate.
function snapshot(ctx,re,s,m) {
  assert.equal(Object.getPrototypeOf(re),ctx.RegExp.prototype);
  const flags = re.flags, d = flags.startsWith("d");
  assert.equal(re.source,d ? "(.)" : ".");
  verifyArray(ctx,m,d ? ["0","1","length","index","input","groups","indices"]
    : ["0","length","index","input","groups"]);
  assert.equal(m.length,d ? 2 : 1);
  assert.equal(own(m,"input"),s);
  assert.equal(own(m,"groups"),undefined);
  let indices = null;
  if (d) {
    const a = own(m,"indices");
    verifyArray(ctx,a,["0","1","length","groups"]);
    assert.equal(a.length,2);
    assert.equal(own(a,"groups"),undefined);
    const first = own(a,0), second = own(a,1);
    assert.equal(new Set([m,a,first,second]).size,4);
    indices = [pair(ctx,first),pair(ctx,second)];
  }
  return { flags,s,start:own(m,"index"),end:own(re,"lastIndex"),
    whole:own(m,0),capture:d ? own(m,1) : null,indices };
}

function prediction(flags,edition) {
  assert.ok(Object.hasOwn(pins,flags));
  assert.ok(edition === "es2025" || edition === "tc39_4111");
  const old = edition === "es2025", d = flags.startsWith("d");
  const events = [], results = [];
  for (const base of flags === "gu" && !old ? [0,2] : [0]) {
    const s = base ? "😀😁" : "😀";
    const start = old ? 1 : base, end = base + 2;
    const whole = s.slice(start,end), capture = d ? s : null;
    const indices = d ? [[start,end],[base,end]] : null;
    const result = { flags,s,start,end,whole,capture,indices };
    results.push(result);
    events.push(["exec",base + 1,result],["notSameValue"]);
    if (d) {
      events.push(["sameValue",start,0]);
      if (!old) events.push(["sameValue",2,2],["compareArray",[0,2],[0,2]],["compareArray",[0,2],[0,2]]);
    } else {
      events.push(["sameValue",whole,s.slice(base)]);
      if (!old) events.push(["sameValue",start,base],["sameValue",end,end]);
    }
  }
  const message = d ? "Expected SameValue(«1», «0») to be true"
    : 'match is the whole pair Expected SameValue(«"\\ude00"», «"😀"») to be true';
  return { results,events,error:old ? message : null };
}

// Install only in a second disposable realm. Restore every original
// descriptor on normal exit, abrupt completion and partial installation.
function trace(ctx,invoke) {
  const changes = [], events = [];
  let current, compares = 0;
  function wrap(owner,key,apply) {
    const before = Object.getOwnPropertyDescriptor(owner,key);
    const value = new Proxy(before.value,{ apply });
    Object.defineProperty(owner,key,{ ...before,value });
    changes.push({ owner,key,before,value });
  }
  try {
    wrap(ctx.RegExp.prototype,"exec",(fn,re,args) => {
      assert.equal(args.length,1);
      const at = own(re,"lastIndex");
      current = Reflect.apply(fn,re,args);
      events.push(["exec",at,snapshot(ctx,re,args[0],current)]);
      compares = 0;
      return current;
    });
    for (const name of ["notSameValue","sameValue","compareArray"]) {
      wrap(ctx.assert,name,(fn,self,args) => {
        assert.equal(self,ctx.assert);
        assert.ok(args.length === 2 || (args.length === 3 && typeof args[2] === "string"));
        const [a,b] = args;
        if (name === "notSameValue") {
          assert.equal(a,current);
          assert.equal(b,null);
          events.push([name]);
        } else if (name === "compareArray") {
          assert.equal(a,own(own(current,"indices"),compares++));
          assert.ok(!current.indices.includes(b));
          events.push([name,pair(ctx,a),pair(ctx,b)]);
        } else events.push([name,a,b]);
        return Reflect.apply(fn,self,args);
      });
    }
    invoke();
  } finally {
    let replaced = false;
    for (const {owner,key,before,value} of changes.reverse()) {
      const now = Object.getOwnPropertyDescriptor(owner,key);
      if (now?.value !== value || now.writable !== before.writable ||
          now.enumerable !== before.enumerable || now.configurable !== before.configurable) replaced = true;
      if (!Reflect.defineProperty(owner,key,before)) replaced = true;
    }
    assert.ok(!replaced,"the Script replaced an observer");
  }
  return events;
}

// The callback boundary permits synthetic controls for both outcomes
// without changing the registered source or guessing the engine version.
export function checkRegExpPairRun(ctx,invoke,flags,edition,instrument) {
  const expected = prediction(flags,edition);
  const ErrorClass = ctx.Test262Error;
  const run = () => {
    if (expected.error === null) invoke();
    else assert.throws(invoke,e => e?.constructor === ErrorClass && e instanceof ErrorClass &&
      e.message === expected.error);
  };
  if (instrument) assert.deepEqual(trace(ctx,run),expected.events);
  else run();
  for (const [i,result] of expected.results.entries()) {
    const suffix = i === 0 ? "" : "2";
    assert.deepEqual(snapshot(ctx,own(ctx,"re"+suffix),own(ctx,"str"+suffix),
      own(ctx,"result"+suffix)),result);
  }
  if (flags === "gu") {
    for (const name of ["re","str","result"]) {
      const a = own(ctx,name), b = own(ctx,name+"2");
      if (expected.error === null) assert.notEqual(a,b);
      else assert.equal(b,undefined);
    }
  }
}

export function observeRegExpPairEdition(cases,harness) {
  let count = 0;
  for (const { row,profile,source } of cases) {
    const flags = validateRegExpPairEdition(row,profile);
    assert.equal(sha256(source),row.sha256,row.path);
    for (const mode of row.modes) {
      const text = (mode === "strict" ? '"use strict";\n' : "") + source;
      const script = new Script(text,{filename:row.path});
      for (const instrument of [false,true]) {
        const ctx = scriptContext();
        for (const name of row.harness) {
          const src = harness.get(name);
          assert.equal(sha256(src),helpers.get(name),name);
          new Script(src,{filename:name}).runInContext(ctx,{timeout:1000});
        }
        checkRegExpPairRun(ctx,() => script.runInContext(ctx,{timeout:1000}),
          flags,pins[flags],instrument);
      }
      count++;
    }
  }
  return count;
}
