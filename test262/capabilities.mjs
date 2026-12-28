// Run a small set of fixed feature probes in disposable processes. These
// describe the development environment only. They cannot produce a receipt.
import { concatStepCapabilities } from "./iterator-concat.mjs";
import { regExpPairCapabilities } from "./regexp-pair-edition.mjs";
import { spawnSync } from "node:child_process";

// ECMA-262 UnicodeSets folding happens before set operations. Positive
// and negative controls distinguish complement timing from a missing
// case equivalence. No capability probe changes the proof selector.
function foldedSets() {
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

const source = `
  const { Script, SourceTextModule, constants, createContext } = require("node:vm");
  const context = createContext(constants.DONT_CONTEXTIFY);
  function parses(source) {
    try { new SourceTextModule(source, { context }); return true; }
    catch (error) {
      if (error.name !== "SyntaxError") throw error;
      return false;
    }
  }
  const temporal = new Script('typeof Temporal !== "object" ? null : Object.getOwnPropertyNames(Temporal)').runInContext(context);
  function fresh(external) {
    const values = new Set();
    for (let i=0; i<2; i++) {
      const ctx = createContext(constants.DONT_CONTEXTIFY);
      if (external) void ctx.Temporal;
      const refs = new Script("[Temporal, Temporal.Duration, Temporal.Duration.compare]").runInContext(ctx);
      for (const ref of refs) values.add(ref);
    }
    return values.size === 6;
  }
  const temporalIsolation = temporal && { hostFirst:fresh(true), scriptFirst:fresh(false) };
  const iterator = new Script(\`
    typeof Iterator !== "function" ? null : {
      concatStep:(${concatStepCapabilities.toString()})(),
      arrayReentry:["keys","values","entries"].map(method => {
        const events = [];
        const target = {
          0:"zero", 1:"one",
          get length() {
            if (!events.length) {
              events.push("length");
              events.push(iter.next().value);
            }
            return 2;
          }
        };
        const iter = Array.prototype[method].call(target);
        try {
          events.push(iter.next().value);
          events.push(iter.next().value);
          return { method, outcome:"normal", events };
        } catch (e) { return { method, outcome:e.name, events }; }
      }),
      dispose:(() => {
        const key = Symbol.dispose;
        if (typeof key !== "symbol") return { symbol:false, callable:false };
        const descriptor = Object.getOwnPropertyDescriptor(Iterator.prototype,key);
        const value = descriptor?.value;
        if (typeof value !== "function") return { symbol:true, callable:false };
        const calls = [];
        const receiver = {
          get return() {
            calls.push("get");
            return function (...args) {
              calls.push({ receiver:this === receiver, count:args.length });
              return 42;
            };
          }
        };
        let outcome;
        try { outcome = typeof value.call(receiver); }
        catch (error) { outcome = error.name; }
        const { writable, enumerable, configurable } = descriptor;
        return { symbol:true, callable:true, name:value.name, length:value.length, writable,
          enumerable, configurable, calls, outcome };
      })(),
      limits:["drop","take"].flatMap(method => [Number.MAX_SAFE_INTEGER,2**53,Infinity].map(limit => {
        const events = [];
        const receiver = {
          get next() { events.push("get next"); return () => { events.push("next"); return { done:true }; }; },
          return() { events.push("return"); return { done:true }; }
        };
        let outcome;
        try {
          Iterator.prototype[method].call(receiver, { valueOf() { events.push("valueOf"); return limit; } });
          outcome = "normal";
        } catch (error) { outcome = error.name; }
        return { method, limit:String(limit), outcome, events };
      })),
      constructor:Object.getOwnPropertyNames(Iterator).filter(k => typeof Object.getOwnPropertyDescriptor(Iterator,k).value === "function"),
      methods:Object.getOwnPropertyNames(Iterator.prototype).filter(k =>
        typeof Object.getOwnPropertyDescriptor(Iterator.prototype,k).value === "function")
    }
  \`).runInContext(context);
  const substitutions = new Script(\`
    (() => {
      function run(groups) {
        const reads = [];
        const rx = /u/;
        rx.exec = () => ({index:0,0:"x",length:1,groups});
        const replace = s => rx[Symbol.replace]("xy",s);
        const direct = [groups.length,groups[2]];
        const paired = replace("$<length>$<2>");
        const numeric = replace("$<2>");
        const result = new Proxy(Object(groups),{
          get(target,p,receiver) {
            reads.push(p);
            return Reflect.get(target,p,receiver);
          }
        });
        rx.exec = () => ({index:0,0:"x",length:1,groups:result});
        return {direct,paired,numeric,throughProxy:replace("$<length>$<2>"),reads};
      }
      return {primitive:run("xyz"),boxed:run(Object("xyz")),ordinary:run({length:3,2:"z"})};
    })()
  \`).runInContext(context,{timeout:1000});
  const regExpSets = new Script(${JSON.stringify("(" + foldedSets.toString() + ")()")})
    .runInContext(context,{timeout:1000});
  const regExpPairs = new Script(${JSON.stringify("(" + regExpPairCapabilities.toString() + ")()")})
    .runInContext(context,{timeout:1000});
  const calendars = new Script('typeof Intl === "object" && typeof Intl.supportedValuesOf === "function" ? Intl.supportedValuesOf("calendar") : null')
    .runInContext(context);
  console.log(JSON.stringify({
    temporalIsolation, iterator, substitutions, regExpPairs, regExpSets, calendars, node: process.versions.node, v8: process.versions.v8, temporal, module: parses("export {};"),
    deferred: parses('import defer * as ns from "./dep.js";'),
    source: parses('import source value from "./dep.js";')
  }));
`;

function probe(flags, executable = process.execPath) {
  const child = spawnSync(executable, [...flags, "--experimental-vm-modules", "-e", source],
    { encoding: "utf8", timeout: 10_000 });
  if (child.error) throw child.error;
  if (child.status !== 0) return { flags, error: child.stderr.trim().slice(0,256), signal: child.signal };
  return { flags, ...JSON.parse(child.stdout) };
}

export function capabilities() {
  const standard = probe([]);
  if (standard.module !== true) throw new Error("Missing SourceTextModule in the standard environment");
  const alternatives = [];
  if (process.env.TEST262_TEMPORAL_NODE) alternatives.push(probe([],process.env.TEST262_TEMPORAL_NODE));
  return { schema: "js-lean.capabilities/1", node: process.versions.node, v8: process.versions.v8,
    standard, alternatives };
}
