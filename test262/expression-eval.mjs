import { createHash } from "node:crypto";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import assert from "node:assert/strict";
import { bindings, counters, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/expression/S12.4_A2_T1.js",{"sha256":"c1bbd528803650683ead06fc50ef365f7408d116f6e7424c714ea1dd0e446e8a","kind":"numbers","probes":0}],
  ["test/language/statements/expression/S12.4_A2_T2.js",{"sha256":"ca53c4ffffa102e965939820c3bcf51920e9e0160761742e77abe5edc7a54b84","kind":"concatenated","probes":0}],
]);

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

const sameList = (a,b) => Array.isArray(a) && a.length === b.length &&
  b.every((x,i) => a[i] === x);
const checked = new WeakMap();
const hash = text => createHash("sha256").update(text).digest("hex");

export function permitsEval(row,profile) {
  const spec = cases.get(row.path);
  return profile === "expressionEval" && spec !== undefined &&
    row.phase === "positive" && row.type === null && row.sha256 === spec.sha256 &&
    sameList(row.flags,[]) && sameList(row.includes,[]) &&
    sameList(row.modes,["sloppy","strict"]) && sameList(row.harness,[...helpers.keys()]);
}

export function verifyEval(row,profile,harness) {
  if (profile !== "expressionEval") return false;
  assert.ok(permitsEval(row,profile),row.path);
  const snapshot = new Map();
  for (const [name,digest] of helpers) {
    const text = harness.get(name);
    assert.equal(typeof text,"string",name);
    assert.equal(hash(text),digest,name);
    snapshot.set(name,text);
  }
  checked.set(row,snapshot);
  return true;
}

const names = ["x","__evaluated"];

function trace(row,mode,spec,source) {
  const {path} = row;
  const snapshot = checked.get(row);
  assert.ok(snapshot,path);
  assert.ok(permitsEval(row,"expressionEval"),path);
  assert.equal(cases.get(path),spec,path);
  assert.equal(hash(source),spec.sha256,path);
  for (const [name,digest] of helpers) assert.equal(hash(snapshot.get(name)),digest,name);

  const ctx = scriptContext({codeGeneration:{strings:true,wasm:false}});
  for (const [name,text] of snapshot) {
    new Script(text,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  const intrinsic = ctx.eval;
  const x = spec.kind === "numbers" ? 1 : "5+1|0===0";
  const events = spec.kind === "numbers" ? [
    ["set","x",x],["get","x",x],["get","x",x],
    ["set","__evaluated",false],["get","__evaluated",false],
    ["set","__evaluated",false],["get","__evaluated",false],
  ] : [
    ["set","x",x],["get","x",x],
    ["set","__evaluated",7],["get","__evaluated",7],
    ["get","x",x],["set","__evaluated",11],["get","__evaluated",11],
  ];
  const complete = counters(ctx,path,names,events);
  const program = (mode === "strict" ? '"use strict";\n' : "") + source;
  const value = new Script(program,{filename:path}).runInContext(ctx,{timeout:1000});
  assert.equal(value,undefined,path);
  assert.equal(ctx.eval,intrinsic,path);
  complete();
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  assert.ok(permitsEval(row,"expressionEval"),path);
  assert.ok(checked.has(row),path);
  const clean = noFailure(ctx,path);
  const intrinsic = ctx.eval;
  assert.equal(typeof intrinsic,"function",path);
  bindings(ctx,path,names,new Map());
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,intrinsic,path);
    const pair = spec.kind === "numbers" ? [1,false] : ["5+1|0===0",11];
    bindings(ctx,path,names,new Map([["x",pair[0]],["__evaluated",pair[1]]]));
    trace(row,mode,spec,source);
  };
});
