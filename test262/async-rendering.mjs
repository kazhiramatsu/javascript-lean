// These cases prove the limits of the pinned Test262 matcher. They
// cannot contribute to either conformance or engine-disagreement counts.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";

const root = "test/built-ins/Function/prototype/toString/";
const cases = new Map([
  ["bound-function.js", "bound"],
  ["proxy-arrow-function.js", "proxy"],
  ["proxy-async-function.js", "proxy"],
  ["proxy-async-generator-function.js", "proxy"],
  ["proxy-async-generator-method-definition.js", "proxy"],
  ["proxy-async-method-definition.js", "proxy"],
  ["proxy-bound-function.js", "proxy"],
  ["proxy-class.js", "proxy"],
  ["proxy-function-expression.js", "proxy"],
  ["proxy-generator-function.js", "proxy"],
  ["proxy-method-definition.js", "proxy"],
  ["symbol-named-builtins.js", "symbol"],
]);

export const renderingProfile = "asyncRendering";

export function validateRendering(row,profile) {
  const {path} = row;
  const key = path.slice(root.length);
  assert.equal(root+key,path,path);
  const kind = cases.get(key);
  assert.ok(kind,path);
  assert.equal(profile,renderingProfile,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],
    ["positive",null,[],["sloppy","strict"]],path);
  assert.deepEqual(row.includes,["nativeFunctionMatcher.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","nativeFunctionMatcher.js"],path);
  return kind;
}

function prepared(row,harness) {
  const ctx = scriptContext();
  for (const file of row.harness) {
    const code = harness.get(file);
    assert.equal(typeof code,"string",file);
    new Script(code,{filename:file}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

const examples = new Script(`(() => {
  function accepts(s) {
    try { validateNativeFunctionSource(s); return true; }
    catch (e) { if (e.constructor !== SyntaxError) throw e; return false; }
  }
  if (accepts('function "x"() { [native code] }')) return false;
  const template = String.fromCharCode(96,41,96);
  for (const name of ["","apply","[Symbol.match]","[Symbol.species]","get [Symbol.species]"]) {
    const begin = "function " + name + "(";
    const end = ") { [native code] }";
    if (!accepts(begin + end)) return false;
    if (accepts(begin + "a=" + template + end)) return false;
  }
  return true;
})()`,{filename:"native-grammar-witnesses.js"});

const intrinsics = new Script(`({
  prototype: Function.prototype, apply: Function.prototype.apply,
  match: RegExp.prototype[Symbol.match],
  getter: Object.getOwnPropertyDescriptor(RegExp, Symbol.species).get
})`,{filename:"native-rendering-intrinsics.js"});

function monitor(ctx,kind,path) {
  const refs = intrinsics.runInContext(ctx,{timeout:1000});
  const original = refs.prototype.toString;
  const events = [];
  const observer = new Proxy(original,{
    apply(fn,receiver,args) {
      const text = Reflect.apply(fn,receiver,args);
      events.push({receiver,text,argc:args.length});
      return text;
    }
  });
  refs.prototype.toString = observer;
  return () => {
    assert.equal(refs.prototype.toString,observer,path);
    refs.prototype.toString = original;
    assert.equal(events.length,kind === "bound" ? 1 : 2,path);
    for (const {receiver,text,argc} of events) {
      assert.equal(typeof receiver,"function",path);
      assert.equal(typeof text,"string",path);
      assert.equal(argc,0,path);
      assert.equal(Reflect.apply(original,receiver,[]),text,path);
    }
    if (kind === "proxy") assert.equal(events[1].receiver,refs.apply,path);
    if (kind === "symbol") {
      assert.equal(events[0].receiver,refs.match,path);
      assert.equal(events[1].receiver,refs.getter,path);
    }
  };
}

export function observeRendering(selection,harness) {
  if (!selection.length) return 0;
  let observations = 0;
  let triedExamples = false;
  for (const {source,row,profile} of selection) {
    const kind = validateRendering(row,profile);
    assert.equal(sha256(source),row.sha256,row.path);
    if (!triedExamples) {
      assert.equal(examples.runInContext(prepared(row,harness),{timeout:1000}),true);
      triedExamples = true;
    }
    for (const mode of row.modes) {
      const code = (mode === "strict" ? '"use strict";\n' : "") + source;
      const script = new Script(code,{filename:row.path});
      // Pin the current engine's behavior first in a pristine realm,
      // then separately inspect each coercion and the inherited apply.
      for (const instrument of [false,true]) {
        const ctx = prepared(row,harness);
        const finish = instrument ? monitor(ctx,kind,row.path) : null;
        const completion = script.runInContext(ctx,{timeout:1000});
        assert.equal(completion,undefined,row.path);
        finish?.();
      }
      observations++;
    }
  }
  return observations;
}
