import test from "node:test";
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { argumentRealm } from "./function-checked.mjs";
import { scriptContext } from "./realm.mjs";

test("both arguments iterator checks retain intrinsic identity and reject altered attributes", () => {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const realm = argumentRealm(ctx,"fresh arguments");
  const run = source => new Script(source).runInContext(ctx,{timeout:1000});
  run("var result = (function(x){ return arguments; })(42), args = (function(x = 0){ return arguments; })();");
  const mapped = realm.read("result"), unmapped = realm.read("args");
  assert.equal(mapped.a[0],42);
  assert.equal(typeof mapped.d.value,"function");
  assert.equal(unmapped.d.get,unmapped.d.set);
  assert.equal(typeof unmapped.d.get,"function");
  assert.notEqual(mapped.a,unmapped.a);
  assert.throws(() => realm.read("x"));
  run("Object.defineProperty(result, Symbol.iterator, { writable: false }); args[Symbol.iterator] = function values(){};");
  for (const name of ["args","result"]) assert.throws(() => realm.read(name));
});
