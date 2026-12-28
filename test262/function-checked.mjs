import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const same = (xs,ys) => Array.isArray(xs) && xs.length === ys.length &&
  ys.every((x,i) => x === xs[i]);

export const scripts = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"]
]);

export function pinned(cases,profiles,helpers = scripts) {
  const verified = new WeakMap();
  const matches = (row,profile) => {
    const allowed = profiles.get(profile);
    const spec = cases.get(row.path);
    return Boolean(allowed && spec && profile === spec.profile && row.sha256 === spec.sha256 &&
      row.phase === "positive" && row.type === null && same(row.flags,allowed.flags) &&
      same(row.includes,allowed.includes ?? []) && same(row.modes,allowed.modes) &&
      same(row.harness,[...helpers.keys()]));
  };
  function permitsEval(row,profile) {
    return matches(row,profile) && cases.get(row.path).dynamic === true;
  }
  function verifyEval(row,profile,harness) {
    if (!profiles.has(profile)) return false;
    assert.ok(matches(row,profile),row.path);
    const bytes = new Map();
    for (const [name,digest] of helpers) {
      const text = harness.get(name);
      assert.equal(typeof text,"string",row.path);
      assert.equal(sha256(text),digest,row.path);
      bytes.set(name,text);
    }
    verified.set(row,bytes);
    return permitsEval(row,profile);
  }
  function requireSource(row,spec,source) {
    assert.equal(cases.get(row.path),spec,row.path);
    assert.ok(matches(row,spec.profile) && verified.has(row),row.path);
    assert.equal(sha256(source),spec.sha256,row.path);
  }
  // This second realm records extra effects. It never contributes
  // additional original Script observations to the reported counts.
  function trace(row,mode,spec,source,install) {
    requireSource(row,spec,source);
    assert.ok(row.modes.includes(mode),row.path);
    const strings = permitsEval(row,spec.profile);
    const ctx = scriptContext({codeGeneration:{strings,wasm:false}});
    for (const [name,text] of verified.get(row)) {
      assert.equal(sha256(text),helpers.get(name),row.path);
      new Script(text,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
    }
    const finish = install(ctx);
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    const result = new Script(text,{filename:row.path}).runInContext(ctx,{timeout:1000});
    finish(result);
  }
  return { permitsEval, verifyEval, requireSource, trace };
}

export function select(cases,profile) {
  return new Map([...cases].filter(([,spec]) => spec.profile === profile));
}
