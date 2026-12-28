import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";

export const privateExponentProfile = "privateExponent";
const cases = new Map([
  ["test/language/expressions/compound-assignment/left-hand-side-private-reference-accessor-property-exp.js",{"sha256":"d95ef7fe489b34a2db95f4ba2f9f7a4ac76fd947788f4143ca77ba3d0d3131f4","readback":"setterCalledWithValue"}],
  ["test/language/expressions/compound-assignment/left-hand-side-private-reference-data-property-exp.js",{"sha256":"2858206f3a686dde14d056a41eb8d4b9319c3eb7fb370682b41438409fdc6550","readback":"fieldValue"}],
]);

export function validatePrivateExponent(row,profile) {
  const spec = cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,privateExponentProfile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,["generated"],["sloppy","strict"],["exponentiation","class-fields-private"],
      [],[...scripts.keys()]],row.path);
}

function run(row,mode,source,harness) {
  const {path} = row;
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const label = path + " [" + mode + "]";
  for (const file of row.harness) {
    const code = harness.get(file);
    assert.equal(sha256(code),scripts.get(file),label);
    new Script(code,{filename:file}).runInContext(ctx,{timeout:1000});
  }
  const errorProto = ctx.TypeError.prototype;
  const actual = [];
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(args.length,3,label);
      assert.equal(args[1],1000,label);
      assert.equal(typeof args[2],"string",label);
      actual.push(args[0]);
      return Reflect.apply(fn,receiver,args);
    }
  });
  const original = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(original,{filename:path}).runInContext(ctx,{timeout:1000});
  assert.equal(result,undefined,label);
  assert.deepEqual(actual,[1000,1000],label);
  const [C,o] = new Script("[C,o]",{filename:"private-exponent-readback.js"})
    .runInContext(ctx,{timeout:1000});
  assert.equal(Object.getPrototypeOf(o),C.prototype,label);
  const key = cases.get(path).readback;
  assert.equal(Reflect.apply(C.prototype[key],o,[]),actual[1],label);
  assert.throws(() => Reflect.apply(C.prototype.compoundAssignment,
    Object.create(C.prototype),[]),e => Object.getPrototypeOf(e) === errorProto,label);
}

export function observePrivateExponent(selection,harness) {
  const seen = new Set();
  let count = 0;
  for (const {row,profile,source} of selection) {
    assert.equal(seen.has(row.path),false,row.path);
    seen.add(row.path);
    validatePrivateExponent(row,profile);
    assert.equal(sha256(source),row.sha256,row.path);
    for (const mode of row.modes) {
      run(row,mode,source,harness);
      count++;
    }
  }
  return count;
}
