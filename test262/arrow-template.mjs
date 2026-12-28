// The original diagnostic and two getter substitutions execute in
// separate realms. Only the native baseline counts as an observation.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

export const arrowTemplateProfile = "arrowTemplate";
const path = "test/language/expressions/arrow-function/dflt-params-template-literal-division.js";
const sha = "4dff929a650c416d1601bb011c932dd2bac74391f856118a80ef076aea4b0e2f";
const labels = [
  "(a = `8` / 2) => a",
  "(a = `8${\"\"}` / 2) => a",
  "(a = `8` / 2, b = `9` / 3) => a + b",
  "(a = `8` /2/ 2) => a",
  "(a = `${/[)]/.source}`) => a",
  "(a = `${1}${/=>/.source}`) => a"
];
const expected = [4,4,7,2,"[)]","1=>"];

export function validateArrowTemplate(row,profile) {
  assert.equal(profile,arrowTemplateProfile,path);
  assert.equal(row.path,path,path);
  assert.equal(row.sha256,sha,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[],[],[...scripts.keys()]],path);
}

function run(row,mode,source,harness,failAt) {
  const label = path + " [" + mode + ", " + (failAt || "native") + "]";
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
  const base = ctx.Function.prototype;
  const alternative = failAt === 5 ? "[\\x29]" : "1[=]>";
  const visited = new Set();
  if (failAt) {
    // Exercise the original assertions against the two alternative
    // renderings. The Lean certificate proves matcher equivalence.
    Object.defineProperty(rx,"source",{...descriptor,get:new Proxy(descriptor.get,{
      apply(fn,receiver,args) {
        assert.equal(args.length,0,label);
        assert.equal(Object.getPrototypeOf(receiver),rx,label);
        assert.equal(Reflect.apply(flags,receiver,[]),"",label);
        assert.ok(!visited.has(receiver),label);
        const value = Reflect.apply(fn,receiver,args);
        const i = visited.size;
        assert.equal(value,["[)]","=>"][i],label);
        visited.add(receiver);
        return i+5 === failAt ? (i === 0 ? alternative : alternative.slice(1)) : value;
      }
    })});
  }
  let called = 0, completed = 0, failure;
  const assertions = ctx.assert;
  assertions.sameValue = new Proxy(assertions.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(receiver,assertions,label);
      assert.equal(args.length,3,label);
      assert.ok(called < (failAt || 6),label);
      const i = called++;
      assert.equal(args[0],i+1 === failAt ? alternative : expected[i],label);
      assert.equal(args[1],expected[i],label);
      assert.equal(args[2],labels[i],label);
      let result;
      try { result = Reflect.apply(fn,receiver,args); }
      catch (error) {
        assert.equal(called,failAt,label);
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
  assert.equal(abrupt,Boolean(failAt),label);
  if (failAt) {
    assert.ok(failure,label);
    assert.equal(caught,failure,label);
    assert.equal(visited.size,failAt-4,label);
  } else {
    assert.equal(result,undefined,label);
    assert.equal(Object.getOwnPropertyDescriptor(rx,"source").get,descriptor.get,label);
  }
  assert.equal(called,failAt || 6,label);
  assert.equal(completed,failAt ? failAt-1 : 6,label);
  // All var declarations are instantiated at Script entry. On the
  // fifth mismatch f6 exists, but its initializer has not run.
  const created = new Set();
  for (let i = 1; i <= 6; i++) {
    const name = "f" + i;
    const f = ctx[name];
    expectData(label,ctx,name,f,true,true,false);
    if (i > called) {
      assert.equal(f,undefined,label);
      continue;
    }
    assert.equal(typeof f,"function",label);
    assert.equal(Object.getPrototypeOf(f),base,label);
    expectData(label,f,"name",name,false,false,true);
    expectData(label,f,"length",0,false,false,true);
    assert.equal(Object.hasOwn(f,"prototype"),false,label);
    created.add(f);
  }
  assert.equal(created.size,called,label);
}

export function observeArrowTemplate(selection,harness) {
  if (!selection.length) return 0;
  assert.equal(selection.length,1,path);
  const [{row,profile,source}] = selection;
  validateArrowTemplate(row,profile);
  assert.equal(sha256(source),sha,path);
  for (const mode of row.modes) {
    run(row,mode,source,harness,0);
    run(row,mode,source,harness,5);
    run(row,mode,source,harness,6);
  }
  return row.modes.length;
}
