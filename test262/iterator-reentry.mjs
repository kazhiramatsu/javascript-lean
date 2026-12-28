// Reentry while a helper's return is closing a suspended yield.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { temporalNode } from "./temporal.mjs";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

export const reentryMessage = "Expected a TypeError to be thrown but no exception was thrown at all";
const prefix = "test/built-ins/Iterator/prototype/";
export const reentryPaths = Object.freeze(["drop","filter","flatMap","map","take"].flatMap(method =>
  ["next","return"].flatMap(op => (method === "flatMap" ? ["-from-inner",""] : [""]).map(suffix =>
    prefix + method + "/suspended-yield-iterator-close-calls-" + op + suffix + ".js"))).sort());

export function validateReentry(row) {
  assert.ok(reentryPaths.includes(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["iterator-helpers"],[],["assert.js","sta.js"]],row.path);
}

const observer = new Script(`(() => {
  const events = [];
  const proto = Object.getPrototypeOf([].values().map(x => x));
  const {apply} = Reflect;
  for (const key of ["next","return"]) {
    proto[key] = new Proxy(proto[key],{
      apply(fn,receiver,args) {
        events.push([key,"call",receiver === it,args.length,returnCallCount]);
        try {
          const result = apply(fn,receiver,args);
          events.push([key,"normal",result.value === undefined ? [] : [result.value],result.done]);
          return result;
        } catch (err) {
          events.push([key,"throw",err.constructor === TypeError ? "TypeError"
            : err.constructor === Test262Error ? "Test262Error" : "other"]);
          throw err;
        }
      }
    });
  }
  return () => JSON.stringify(events);
})()`);

function trial(row,source,mode,fresh,inspect) {
  const ctx = fresh(), failure = ctx.Test262Error;
  const events = inspect && observer.runInContext(ctx,{timeout:1000});
  const text = (mode === "strict" ? '"use strict";\n' : "") + source;
  const original = new Script(text,{filename:row.path});
  let outcome = "pass";
  try { original.runInContext(ctx,{timeout:1000}); }
  catch (err) {
    assert.ok(err instanceof failure && err.constructor === failure,row.path);
    outcome = err.message;
  }
  return {outcome, count:ctx.returnCallCount, events:inspect ? JSON.parse(events()) : []};
}

function trials({row,source},harness) {
  validateReentry(row);
  assert.equal(sha256(source),row.sha256);
  const fresh = () => {
    const ctx = scriptContext();
    for (const key of row.harness) {
      new Script(harness.get(key),{filename:key}).runInContext(ctx,{timeout:1000});
    }
    return ctx;
  };
  return row.modes.map(mode => {
    const raw = trial(row,source,mode,fresh,false);
    const trace = trial(row,source,mode,fresh,true);
    assert.equal(raw.outcome,trace.outcome);
    assert.equal(raw.count,trace.count);
    return {mode,...trace};
  });
}

export function checkReentryTrace(path,trace,corrected) {
  assert.ok(reentryPaths.includes(path),path);
  const inner = path.endsWith("-from-inner.js");
  const op = path.includes("-calls-return") ? "return" : "next";
  assert.equal(trace.outcome,corrected ? "pass" : reentryMessage,path);
  assert.equal(trace.count,1,path);
  assert.deepEqual(trace.events,[
    ["next","call",true,0,0],["next","normal",[inner ? 456 : 123],false],
    ["return","call",true,0,0],[op,"call",true,0,1],
    corrected ? [op,"throw","TypeError"] : [op,"normal",[],true],
    corrected ? ["return","normal",[],true] : ["return","throw","Test262Error"],
  ],path);
}

export function observeReentry(row,source,harness) {
  const runs = trials({row,source},harness);
  for (const trace of runs) checkReentryTrace(row.path,trace,false);
  return runs.length;
}

const entry = fileURLToPath(import.meta.url);
function measure(cases,harness,executable) {
  assert.ok(executable && isAbsolute(executable),"expected an absolute path to Node.js");
  const helpers = ["sta.js","assert.js"].map(key => [key,harness.get(key)]);
  const input = JSON.stringify({cases,helpers});
  const output = execFileSync(executable,[entry],{
    input,encoding:"utf8",timeout:30_000,env:{...process.env,NODE_OPTIONS:"",NODE_PATH:""},
    stdio:["pipe","pipe","inherit"],
  });
  const result = JSON.parse(output);
  assert.deepEqual(result.rows.map(r => [r.path,r.sha256,r.trials.map(t => t.mode)]),
    cases.map(({row}) => [row.path,row.sha256,row.modes]));
  return result;
}

export function compareReentry(separate,harness) {
  const cases = separate.filter(c => c.profile === "iteratorResume");
  if (!cases.length) return null;
  assert.deepEqual(cases.map(c => c.row.path).sort(),reentryPaths);
  const other = measure(cases,harness,process.env.TEST262_TEMPORAL_NODE);
  assert.equal("v"+other.node,temporalNode);
  let observations = 0;
  for (const row of other.rows) for (const trace of row.trials) {
    checkReentryTrace(row.path,trace,true);
    observations++;
  }
  return {node:temporalNode,files:cases.length,observations};
}

export function reentryCapabilities(inv) {
  const cases = reentryPaths.map(path => {
    const row = inv.files.get(path);
    return {row,source:inv.read(row)};
  });
  const reports = [measure(cases,inv.harness,process.execPath)];
  if (process.env.TEST262_TEMPORAL_NODE) reports.push(measure(cases,inv.harness,process.env.TEST262_TEMPORAL_NODE));
  return reports;
}

if (process.argv[1] === entry) {
  const {cases,helpers} = JSON.parse(readFileSync(0,"utf8"));
  const harness = new Map(helpers);
  const rows = cases.map(c => ({path:c.row.path,sha256:c.row.sha256,trials:trials(c,harness)}));
  console.log(JSON.stringify({node:process.versions.node,v8:process.versions.v8,rows}));
}
