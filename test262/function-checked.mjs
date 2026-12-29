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
    const timeout = profiles.get(spec.profile).scriptTimeoutMs ?? 1000;
    assert.ok(Number.isSafeInteger(timeout) && timeout > 0 && timeout <= 5000,row.path);
    const result = new Script(text,{filename:row.path}).runInContext(ctx,{timeout});
    finish(result);
  }
  return { permitsEval, verifyEval, requireSource, trace };
}

// The first read of arguments[Symbol.iterator] in V8 can materialize the
// values function of the observing realm. Both the intrinsic and the actual
// descriptor must be read in the original Script context.
export function argumentRealm(ctx,path) {
  const {root,proto,originalEval,iterator,key} = new Script(`({
    root:Object.prototype, proto:Function.prototype, originalEval:eval,
    iterator:Array.prototype.values, key:Symbol.iterator
  })`).runInContext(ctx,{timeout:1000});
  assert.equal(key,Symbol.iterator,path);
  assert.equal(Object.getPrototypeOf(iterator),proto,path);
  function read(binding) {
    assert.ok(binding === "args" || binding === "result",path);
    const {a,descriptor,d} = new Script(`({
      a:${binding}, descriptor:Object.getOwnPropertyDescriptor(${binding},Symbol.iterator),
      d:Object.getOwnPropertyDescriptor(${binding},"callee")
    })`).runInContext(ctx,{timeout:1000});
    assert.deepEqual({...descriptor},
      {value:iterator,writable:true,enumerable:false,configurable:true},path);
    return {a,d};
  }
  return {root,proto,originalEval,read};
}

export function select(cases,profile) {
  return new Map([...cases].filter(([,spec]) => spec.profile === profile));
}
