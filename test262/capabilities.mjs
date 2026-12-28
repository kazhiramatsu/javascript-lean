// Run a small set of fixed feature probes in disposable processes. These
// describe the development environment only. They cannot produce a receipt.
import { spawnSync } from "node:child_process";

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
  const calendars = new Script('typeof Intl === "object" && typeof Intl.supportedValuesOf === "function" ? Intl.supportedValuesOf("calendar") : null')
    .runInContext(context);
  console.log(JSON.stringify({
    temporalIsolation, iterator, calendars, node: process.versions.node, v8: process.versions.v8, temporal, module: parses("export {};"),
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

function reentry(inputs, executable = process.execPath) {
  const entry = new URL("./iterator-reentry.mjs",import.meta.url);
  const program = `
    import { readFileSync } from "node:fs";
    import { reentryTrials } from ${JSON.stringify(entry.href)};
    const {cases,helpers} = JSON.parse(readFileSync(0,"utf8"));
    const rows = cases.map(test => ({path:test.row.path, trials:reentryTrials(test,new Map(helpers))}));
    console.log(JSON.stringify({node:process.versions.node, v8:process.versions.v8, rows}));
  `;
  const child = spawnSync(executable,["--input-type=module","-e",program],
    {input:inputs,encoding:"utf8",timeout:30_000});
  if (child.error) throw child.error;
  if (child.status !== 0) throw new Error(child.stderr.slice(0,1024));
  return JSON.parse(child.stdout);
}

export async function reentryCapabilities(inv) {
  const { reentryPaths } = await import("./iterator-reentry.mjs");
  const cases = reentryPaths.map(path => {
    const row = inv.files.get(path);
    return {row,source:inv.read(row)};
  });
  const helpers = ["sta.js","assert.js"].map(key => [key,inv.harness.get(key)]);
  const input = JSON.stringify({cases,helpers});
  const reports = [reentry(input)];
  if (process.env.TEST262_TEMPORAL_NODE) reports.push(reentry(input,process.env.TEST262_TEMPORAL_NODE));
  return reports;
}

export function capabilities() {
  const standard = probe([]);
  if (standard.module !== true) throw new Error("Missing SourceTextModule in the standard environment");
  const alternatives = [];
  if (process.env.TEST262_TEMPORAL_NODE) alternatives.push(probe([],process.env.TEST262_TEMPORAL_NODE));
  return { schema: "js-lean.capabilities/1", node: process.versions.node, v8: process.versions.v8,
    standard, alternatives };
}
