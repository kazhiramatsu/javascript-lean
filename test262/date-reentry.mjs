// The outer year setter must retain the time read before valueOf runs.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { temporalNode } from "./temporal.mjs";

export const datePaths = Object.freeze(["setFullYear","setUTCFullYear"].flatMap(method =>
  ["invalid","valid"].map(state => "test/built-ins/Date/prototype/" + method +
    "/date-value-read-before-tonumber-time-part-correct-when-set-to-" + state + ".js")).sort());

export const legacyDatePaths = Object.freeze(["invalid","valid"].map(state =>
  "test/annexB/built-ins/Date/prototype/setYear/date-value-read-before-tonumber-time-part-correct-when-set-to-" +
    state + ".js"));
export const allDatePaths = Object.freeze([...legacyDatePaths,...datePaths]);

export function validateDate(row,profile) {
  const paths = profile === undefined ? allDatePaths : profile === "dateMutation" ? datePaths :
    profile === "annexDateHook" ? legacyDatePaths : [];
  assert.ok(paths.includes(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[],[],["assert.js","sta.js"]],row.path);
}

const inspect = new Script(`(() => {
  const events = [];
  const read = Function.call.bind(Date.prototype.getTime);
  const { apply } = Reflect;
  const encode = x => Number.isNaN(x) ? "NaN" : Object.is(x,-0) ? "-0" : x;
  for (const name of ["setHours","setUTCHours","setTime","setUTCFullYear","setFullYear","setYear"]) {
    Date.prototype[name] = new Proxy(Date.prototype[name], {
      apply(fn,self,args) {
        events.push([name,"enter",self === dt,encode(read(self)),valueOfCalled ?? null,
          args.map(v => typeof v === "object" ? v === value ? "value" : "other" : encode(v))]);
        const result = apply(fn,self,args);
        events.push([name,"exit",encode(result),encode(read(self)),valueOfCalled ?? null]);
        return result;
      }
    });
  }
  return () => JSON.stringify(events);
})()`);

const readState = new Script(`JSON.stringify([
  valueOfCalled, result, dt.getTime(), dt.getUTCFullYear(), dt.getUTCMonth(), dt.getUTCDate(),
  dt.getUTCHours(), dt.getUTCMinutes(), dt.getUTCSeconds(), dt.getUTCMilliseconds()
])`);

function trial(row,src,harness,instrumented) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const k of row.harness) new Script(harness.get(k),{filename:k}).runInContext(ctx,{timeout:1000});
  const events = instrumented && inspect.runInContext(ctx,{timeout:1000});
  const failure = ctx.Test262Error;
  let outcome = "pass";
  try { src.runInContext(ctx,{timeout:1000}); }
  catch (e) {
    assert.ok(e instanceof failure && e.constructor === failure,row.path);
    outcome = e.message;
  }
  const state = JSON.parse(readState.runInContext(ctx,{timeout:1000}));
  return {outcome,state,events:instrumented ? JSON.parse(events()) : []};
}

function trials({row,source},harness) {
  validateDate(row);
  assert.equal(sha256(source),row.sha256,row.path);
  assert.equal(Intl.DateTimeFormat("en").resolvedOptions().timeZone,"UTC",row.path);
  return row.modes.map(mode => {
    const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source,{filename:row.path});
    const raw = trial(row,script,harness,false);
    const trace = trial(row,script,harness,true);
    assert.deepEqual(trace.state,raw.state,row.path);
    assert.equal(trace.outcome,raw.outcome,row.path);
    return {mode,...trace};
  });
}

// Both pinned runtimes read back the inner setTime. A future change in either
// must trigger review even when the first failing Test262 assertion is unchanged.
export function checkDateTrace(path,trace) {
  assert.ok(allDatePaths.includes(path),path);
  const legacy = legacyDatePaths.includes(path);
  const utc = path.includes("/setUTCFullYear/");
  const hours = utc ? "setUTCHours" : "setHours";
  const year = legacy ? "setYear" : utc ? "setUTCFullYear" : "setFullYear";
  const invalid = path.endsWith("-invalid.js");
  const replacement = invalid ? "NaN" : 129600000;
  // setYear maps 1 to 1901. The full-year setters keep it as year 1.
  const final = legacy ? (invalid ? -2177452800000 : -2177323200000)
    : (invalid ? -62135596800000 : -62135467200000);
  const hour = invalid ? 0 : 12;
  assert.equal(trace.outcome,
    "hours value still intact Expected SameValue(«" + hour + "», «1») to be true",path);
  assert.deepEqual(trace.state,[1,final,final,legacy ? 1901 : 1,0,invalid ? 1 : 2,hour,0,0,0],path);
  assert.deepEqual(trace.events,[
    [hours,"enter",true,0,null,[1,2,3,4]],
    [hours,"exit",3723004,3723004,null],
    [year,"enter",true,3723004,0,["value"]],
    ["setTime","enter",true,3723004,1,[replacement]],
    ["setTime","exit",replacement,replacement,1],
    [year,"exit",final,final,1],
  ],path);
}

export function observeDate(row,source,harness) {
  const runs = trials({row,source},harness);
  for (const trace of runs) checkDateTrace(row.path,trace);
  return runs.length;
}

const entry = fileURLToPath(import.meta.url);
function measure(cases,harness,executable) {
  assert.ok(executable && isAbsolute(executable),"expected an absolute path to Node.js");
  const helpers = ["sta.js","assert.js"].map(key => [key,harness.get(key)]);
  const output = execFileSync(executable,[entry],{
    input:JSON.stringify({cases,helpers}),encoding:"utf8",timeout:30_000,
    env:{...process.env,NODE_OPTIONS:"",NODE_PATH:""},stdio:["pipe","pipe","inherit"],
  });
  const result = JSON.parse(output);
  assert.deepEqual(result.rows.map(r => [r.path,r.sha256,r.trials.map(t => t.mode)]),
    cases.map(({row}) => [row.path,row.sha256,row.modes]));
  return result;
}

export function compareDates(separate,harness) {
  const cases = [];
  for (const [profile,paths] of [["dateMutation",datePaths],["annexDateHook",legacyDatePaths]]) {
    const batch = separate.filter(c => c.profile === profile);
    if (!batch.length) continue;
    assert.deepEqual(batch.map(c => c.row.path).sort(),paths);
    cases.push(...batch);
  }
  if (!cases.length) return null;
  const other = measure(cases,harness,process.env.TEST262_TEMPORAL_NODE);
  assert.equal("v"+other.node,temporalNode);
  let observations = 0;
  for (const row of other.rows) for (const trace of row.trials) {
    checkDateTrace(row.path,trace);
    observations++;
  }
  return {node:temporalNode,files:cases.length,observations};
}

export function dateCapabilities(inv) {
  const cases = allDatePaths.map(path => {
    const row = inv.files.get(path);
    return {row,source:inv.read(row)};
  });
  const results = [measure(cases,inv.harness,process.execPath)];
  if (process.env.TEST262_TEMPORAL_NODE) results.push(measure(cases,inv.harness,process.env.TEST262_TEMPORAL_NODE));
  return results;
}

if (process.argv[1] === entry) {
  const {cases,helpers} = JSON.parse(readFileSync(0,"utf8"));
  const harness = new Map(helpers);
  const rows = cases.map(c => ({path:c.row.path,sha256:c.row.sha256,trials:trials(c,harness)}));
  console.log(JSON.stringify({node:process.versions.node,v8:process.versions.v8,rows}));
}
