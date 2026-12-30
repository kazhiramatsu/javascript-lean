import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/comments/hashbang/line-terminator-carriage-return.js",{"sha256":"148b57d59873b0f426c77f28568a03a57537c4bf92738df6fa39c59c95d76bf6","kind":"cr","probes":0,"profile":"hashbangScript"}],
  ["test/language/comments/hashbang/line-terminator-line-separator.js",{"sha256":"d175ceaad4d84666c82fec87e5739e73098ddfadbc9ff559ce06b24bfddb21f4","kind":"ls","probes":0,"profile":"hashbangScript"}],
  ["test/language/comments/hashbang/line-terminator-paragraph-separator.js",{"sha256":"990f0cd670ea79de0a7ae8ec79381a1a8d5703996ac65b802772c63d42f3e9ac","kind":"ps","probes":0,"profile":"hashbangScript"}],
  ["test/language/comments/hashbang/not-empty.js",{"sha256":"a21efdb9b883616240ebcece4ea26163ca2e08aee6c418d2e662ccb7ee65f3d0","kind":"empty","probes":0,"profile":"hashbangScript"}],
  ["test/language/comments/hashbang/use-strict.js",{"sha256":"fc6740f876447b8b20ce6f1a65018556466a6c0497ac0cd972246c73db54e375","kind":"sloppy","probes":0,"profile":"hashbangScript"}],
]);

export const hashbangScriptPaths = [...cases.keys()];

export function validateHashbangScript(row,profile) {
  const spec = cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.equal(row.phase,"positive",row.path);
  assert.equal(row.type,null,row.path);
  assert.deepEqual(row.flags,["raw"],row.path);
  assert.deepEqual(row.modes,["raw"],row.path);
  assert.deepEqual(row.features,["hashbang"],row.path);
  assert.deepEqual(row.includes,[],row.path);
  assert.deepEqual(row.harness,[],row.path);
  return spec;
}

export function observeHashbangScript({row,source,profile}) {
  const spec = validateHashbangScript(row,profile);
  const { path } = row;
  assert.equal(sha256(source),spec.sha256,path);
  assert.ok(source.startsWith("#!"),path);
  const i = source.search(/[\r\n\u2028\u2029]/u);
  assert.ok(i >= 2,path);
  const first = {cr:"\r",ls:"\u2028",ps:"\u2029",empty:"\n",sloppy:"\n"};
  assert.equal(source[i],first[spec.kind],path);
  if (spec.kind === "sloppy") assert.equal(source.slice(2,i),'"use strict"',path);
  if (["cr","ls","ps"].includes(spec.kind)) assert.equal(source[i+1],"{",path);
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  assert.equal("assert" in ctx,false,path);
  assert.equal("Test262Error" in ctx,false,path);
  const names = Reflect.ownKeys(ctx);
  // No wrapper, metadata rewrite, BOM stripping, or harness injection.
  const result = new Script(source,{filename:path}).runInContext(ctx,{timeout:1000});
  assert.equal(result,undefined,path);
  assert.deepEqual(Reflect.ownKeys(ctx),names,path);
  return 1;
}
