import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { localeASCII, observeLocaleASCII } from "./string-locale-case.mjs";

test("the observed input rows match the finite Lean domain in order", () => {
  const src = readFileSync(new URL("../lean/ObjectStringLocaleASCII.lean", import.meta.url), "utf8");
  const read = name => {
    const [, values] = src.split("def " + name + " : List String :=");
    return JSON.parse(values.trimStart().split("\n", 1)[0]);
  };
  for (const direction of ["lower", "upper"]) {
    const inputs = [...read("common"), ...read(direction)];
    assert.deepEqual(localeASCII[direction], inputs);
    assert.equal(new Set(inputs).size, 15);
    assert.ok(Object.isFrozen(localeASCII[direction]));
  }
});

test("the no-argument observation preserves the global and records the actual version", () => {
  const ctx = scriptContext();
  const own = new Script("Reflect.ownKeys(globalThis)").runInContext(ctx);
  assert.deepEqual(observeLocaleASCII(ctx), {
    locale: "en-US", unicode: process.versions.unicode, lower: 15, upper: 15,
  });
  assert.deepEqual(new Script("Reflect.ownKeys(globalThis)").runInContext(ctx), own);
});

test("reject an unexpected locale or one incorrect conversion, including mixed-case inputs", () => {
  const wrongLocale = scriptContext();
  new Script("Intl.DateTimeFormat = function(){this.resolvedOptions = () => ({locale:'tr'});}").runInContext(wrongLocale);
  assert.throws(() => observeLocaleASCII(wrongLocale), /en-US/);
  for (const [dir, name] of [["lower", "toLocaleLowerCase"], ["upper", "toLocaleUpperCase"]]) {
    const ctx = scriptContext();
    new Script(`{
      const original = String.prototype.${name};
      String.prototype.${name} = function() {
        return String(this) === "GnulLuNa" ? "mismatch" : Reflect.apply(original, this, []);
      };
    }`).runInContext(ctx);
    assert.throws(() => observeLocaleASCII(ctx), new RegExp("locale case " + dir));
  }
});
