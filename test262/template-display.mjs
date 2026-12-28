// The original diagnostic and two getter substitutions execute in
// separate realms. Only the native baseline counts as an observation.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

export const templateDisplayProfile = "templateDisplay";
const path = "test/language/expressions/template-literal/division-after-template-tail.js";
const sha = "d876afad33c6701ab10d672abd1b2e05e36f438930714b48495f8cd3bb1d05e4";
const labels = [
  "`4${0}` / 2",
  "`4${0}` / 2 / 1",
  "`${1}${2}` /3/ 4",
  "(`8${\"\"}` / 2)",
  "regular expressions after TemplateHead and TemplateMiddle"
];
const names = ["a","b","c","d","e"];
const values = [20,20,1,4,"ab"];

export function validateTemplateDisplay(row,profile) {
  assert.equal(profile,templateDisplayProfile,path);
  assert.equal(row.path,path,path);
  assert.equal(row.sha256,sha,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[],[],[...scripts.keys()]],path);
}

function run(row,mode,source,harness,alter) {
  const label = path + " [" + mode + ", " + (alter || "native") + "]";
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const file of row.harness) {
    const code = harness.get(file);
    assert.equal(typeof code,"string",label);
    assert.equal(sha256(code),scripts.get(file),label);
    new Script(code,{filename:file}).runInContext(ctx,{timeout:1000});
  }
  const errorType = ctx.Test262Error;
  const rx = ctx.RegExp.prototype;
  const descriptor = Object.getOwnPropertyDescriptor(rx,"source");
  const flags = Object.getOwnPropertyDescriptor(rx,"flags").get;
  const seen = new Set();
  const actual = values.slice();
  if (alter) {
    actual[4] = alter === "a" ? "\\x61b" : "a\\x62";
    // A supplementary check on a separate realm. Both getters must
    // finish, even when the first spelling is the one that changes.
    Object.defineProperty(rx,"source",{...descriptor,get:new Proxy(descriptor.get,{
      apply(fn,receiver,args) {
        assert.equal(args.length,0,label);
        assert.equal(Object.getPrototypeOf(receiver),rx,label);
        assert.equal(Reflect.apply(flags,receiver,[]),"",label);
        assert.ok(!seen.has(receiver),label);
        const text = Reflect.apply(fn,receiver,args);
        assert.equal(text,["a","b"][seen.size],label);
        seen.add(receiver);
        if (text !== alter) return text;
        return text === "a" ? "\\x61" : "\\x62";
      }
    })});
  }
  function snapshot(i) {
    for (let j = 0;j < names.length;j++)
      expectData(label,ctx,names[j],j<=i ? actual[j] : undefined,true,true,false);
  }
  let called = 0, completed = 0, failure;
  const assertions = ctx.assert;
  assertions.sameValue = new Proxy(assertions.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(receiver,assertions,label);
      assert.equal(args.length,3,label);
      assert.ok(called < values.length,label);
      const i = called++;
      snapshot(i);
      assert.equal(args[0],actual[i],label);
      assert.equal(args[1],values[i],label);
      assert.equal(args[2],labels[i],label);
      let result;
      try { result = Reflect.apply(fn,receiver,args); }
      catch (error) {
        assert.ok(alter,label);
        assert.equal(i,4,label);
        assert.equal(Object.getPrototypeOf(error),errorType.prototype,label);
        failure = error;
        throw error;
      }
      assert.equal(result,undefined,label);
      completed++;
      return result;
    }
  });
  const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source,{filename:path});
  let abrupt = false, caught, result;
  try { result = script.runInContext(ctx,{timeout:1000}); }
  catch (error) { abrupt = true; caught = error; }
  assert.equal(abrupt,Boolean(alter),label);
  if (alter) {
    assert.ok(failure,label);
    assert.equal(caught,failure,label);
    assert.equal(seen.size,2,label);
  } else {
    assert.equal(result,undefined,label);
    assert.equal(Object.getOwnPropertyDescriptor(rx,"source").get,descriptor.get,label);
  }
  assert.equal(called,5,label);
  assert.equal(completed,alter ? 4 : 5,label);
  snapshot(4);
}

export function observeTemplateDisplay(selection,harness) {
  if (!selection.length) return 0;
  assert.equal(selection.length,1,path);
  const [{row,profile,source}] = selection;
  validateTemplateDisplay(row,profile);
  assert.equal(sha256(source),sha,path);
  for (const mode of row.modes) {
    run(row,mode,source,harness,null);
    run(row,mode,source,harness,"a");
    run(row,mode,source,harness,"b");
  }
  return row.modes.length;
}
