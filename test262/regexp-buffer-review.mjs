import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { temporalNode } from "./temporal.mjs";

// TC39 proposal-regexp-buffer-boundaries at 23279d1d82df38972fe5fba6029910486b194591.
// Each row pins the first literal, including flag and escape case.
// Quantifier error tests are excluded. Either grammar rejects those.
const primary = "v25.2.1";
const base = "test/built-ins/RegExp/buffer-boundaries/";
const paths = new Map([
  [base + "slash-lower-case-z-matches-end-of-buffer-u-mode.js",
    {profile:"regExpBufferEnd",mode:"u",pattern:"x\\z",
      sha256:"3d6df52e6fa1ef8ec1b7e14f4a0854bc6c4aaa55b5425f5aa689b30c8fe2f08e"}],
  [base + "slash-lower-case-z-matches-end-of-buffer-v-mode.js",
    {profile:"regExpBufferEnd",mode:"v",pattern:"x\\z",
      sha256:"455662f1955cfba1cf7699d5f6deac902fd64dccafafec853dfaeb02cea69d53"}],
  [base + "slash-upper-case-a-matches-start-of-buffer-u-mode.js",
    {profile:"regExpBufferStart",mode:"u",pattern:"\\Ax",
      sha256:"4b64ea3df13f87ce0edd4f9f45a4299de78414dcfd71cad496c5eeb7d91ca64a"}],
  [base + "slash-upper-case-a-matches-start-of-buffer-v-mode.js",
    {profile:"regExpBufferStart",mode:"v",pattern:"\\Ax",
      sha256:"70c8eb003d70f0dce491c5ebcb26b47eeffbc8be593cf2089ca007e0945e2508"}],
  [base + "slash-upper-case-z-matches-lineterminatorsequence-end-of-buffer-u-mode.js",
    {profile:"regExpBufferFinal",mode:"u",pattern:"x\\Z",
      sha256:"f0769deadd9880ded51422a1d50afd794fdc72a7c8b92010f90d21bce86aecac"}],
  [base + "slash-upper-case-z-matches-lineterminatorsequence-end-of-buffer-v-mode.js",
    {profile:"regExpBufferFinal",mode:"v",pattern:"x\\Z",
      sha256:"81ce109e4f64f6b36da5fc8d45be742b98f63437e5a0408a083e12a6455d49a9"}],
  [base + "syntax/u-mode.js",
    {profile:"regExpBufferForms",mode:"u",pattern:"\\A",
      sha256:"44391ff68b666849b00d41ba2cd086be6e929fa705257ec9d5843ec47d555bf8"}],
  [base + "syntax/v-mode.js",
    {profile:"regExpBufferForms",mode:"v",pattern:"\\A",
      sha256:"b6d5bedc70651b6f306fd85d262caafc052edca7832462d182549873db22dfe0"}],
]);
export const regExpBufferDifferences = Object.freeze([...paths.keys()]);
export const regExpBufferProfiles = Object.freeze([...new Set([...paths.values()].map(x => x.profile))]);
export function regExpBufferProfile(path) {
  return paths.get(path)?.profile;
}

export function validateRegExpBuffer(row,profile = regExpBufferProfile(row.path)) {
  const meta = paths.get(row.path);
  assert.ok(meta,row.path);
  assert.equal(profile,meta.profile,row.path);
  assert.equal(row.sha256,meta.sha256,row.path);
  const features = ["regexp-buffer-boundaries"];
  if (profile !== "regExpBufferForms") features.push("regexp-lookbehind");
  if (meta.mode === "v") features.push("regexp-v-flag");
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,[],["assert.js","sta.js"]],row.path);
}

const reason = (pattern,mode) => "Invalid regular expression: /" + pattern + "/" + mode + ": Invalid escape";

export function regExpBufferMessage(path) {
  const spec = paths.get(path);
  assert.ok(spec,path);
  return reason(spec.pattern,spec.mode);
}

// Each isolated probe covers construction and literal parsing separately.
// The two control patterns prevent disabled u/v engines from being counted.
const probes = [
  ["^q$","q",true],["^q$","x",false],
  ["\\A","q"],["\\z","q"],["\\Z","q\n"],
  ["\\Aq\\Z","q\n"],["q\\z","q"],["\\Aq","q"],["q\\Z","q"],["q\\z","q\n"],
];

function matrix(trial) {
  const answers = [];
  for (const mode of ["u","v"]) {
    for (const [pattern,input,control] of probes) {
      for (const form of ["literal","constructor"]) {
        answers.push({mode,pattern,input,form,...trial(mode,pattern,input,form,control)});
      }
    }
  }
  return answers;
}

function syntaxFailure(error) {
  assert.ok(error instanceof SyntaxError && error.constructor === SyntaxError);
  assert.equal(error.name,"SyntaxError");
  assert.equal(typeof error.message,"string");
  return {error:error.name,message:error.message};
}

const blank = () => scriptContext({codeGeneration:{strings:false,wasm:false}});

export function observeRegExpBufferSyntax() {
  const ctx = blank();
  return matrix((mode,pattern,input,form) => {
    let re;
    try {
      re = form === "constructor" ? new RegExp(pattern,mode) :
        new Script("/" + pattern + "/" + mode).runInContext(ctx,{timeout:1000});
    } catch (error) {
      return syntaxFailure(error);
    }
    return {value:re.test(input)};
  });
}

export function validateRegExpBufferSyntax(probe) {
  const expected = matrix((mode,pattern,input,form,control) => control === undefined ?
    {error:"SyntaxError",message:reason(pattern,mode)} : {value:control});
  assert.deepEqual(probe,expected);
  return {probes:expected.length,unsupported:expected.filter(x => x.error).length};
}

function run({row,source,profile},harness) {
  validateRegExpBuffer(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  const outcomes = row.modes.map(mode => {
    const ctx = blank();
    for (const filename of row.harness) {
      const text = harness.get(filename);
      assert.equal(typeof text,"string",filename);
      new Script(text,{filename}).runInContext(ctx,{timeout:1000});
    }
    const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
    let script;
    try {
      script = new Script(raw,{filename:row.path});
    } catch (error) {
      return {mode,phase:"parse",...syntaxFailure(error)};
    }
    // A feature landing must not be counted as an early error.
    script.runInContext(ctx,{timeout:1000});
    return {mode,phase:"passed"};
  });
  return {path:row.path,sha256:row.sha256,outcomes};
}

function required(row) {
  const message = regExpBufferMessage(row.path);
  const outcomes = row.modes.map(mode => ({mode,phase:"parse",error:"SyntaxError",message}));
  return {path:row.path,sha256:row.sha256,outcomes};
}

let sample;
export function observeRegExpBuffer(row,source,harness) {
  assert.equal(process.version,primary);
  validateRegExpBufferSyntax(sample ??= observeRegExpBufferSyntax());
  const actual = run({row,source},harness);
  assert.deepEqual(actual,required(row),row.path);
  return actual.outcomes.length;
}

const file = fileURLToPath(import.meta.url);
function measure(cases,harness,exe) {
  assert.ok(exe && isAbsolute(exe),"missing pinned runtime for RegExp buffer boundaries");
  const helpers = ["assert.js","sta.js"].map(name => [name,harness.get(name)]);
  const input = JSON.stringify({cases:cases.map(({row,source,profile}) =>
    ({row,source,profile})),helpers});
  const stdout = execFileSync(exe,[file],{input,encoding:"utf8",timeout:45000,
    stdio:["pipe","pipe","inherit"],env:{...process.env,NODE_OPTIONS:"",NODE_PATH:""}});
  return JSON.parse(stdout);
}

export function validateRegExpBufferBatch(cases,result,version) {
  assert.ok([primary,temporalNode].includes(version));
  assert.equal(result.node,version);
  const counts = validateRegExpBufferSyntax(result.probe);
  const seen = new Set();
  const expected = cases.map(({row,profile,source}) => {
    validateRegExpBuffer(row,profile);
    assert.equal(sha256(source),row.sha256,row.path);
    assert.ok(!seen.has(row.path),"duplicate buffer assertion Script");
    seen.add(row.path);
    return required(row);
  });
  assert.deepEqual(result.rows,expected);
  return {node:version,files:cases.length,observations:expected.reduce((n,r) => n+r.outcomes.length,0),
    ...counts};
}

export function compareRegExpBuffers(separate,harness) {
  const cases = separate.filter(c => regExpBufferProfiles.includes(c.profile) || paths.has(c.row.path));
  if (!cases.length) return null;
  const other = measure(cases,harness,process.env.TEST262_TEMPORAL_NODE);
  return validateRegExpBufferBatch(cases,other,temporalNode);
}

export function regExpBufferCapabilities(inv) {
  const cases = regExpBufferDifferences.map(path => {
    const row = inv.files.get(path);
    return {row,source:inv.read(row),profile:regExpBufferProfile(path)};
  });
  const output = [measure(cases,inv.harness,process.execPath)];
  if (process.env.TEST262_TEMPORAL_NODE) {
    output.push(measure(cases,inv.harness,process.env.TEST262_TEMPORAL_NODE));
  }
  return output;
}

if (process.argv[1] === file) {
  const {cases,helpers} = JSON.parse(readFileSync(0,"utf8"));
  const harness = new Map(helpers);
  const rows = cases.map(c => run(c,harness));
  const probe = observeRegExpBufferSyntax();
  console.log(JSON.stringify({node:process.version,rows,probe}));
}
