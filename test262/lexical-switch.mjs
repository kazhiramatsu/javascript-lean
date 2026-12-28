import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, instrument, makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/const/syntax/with-initializer-case-expression-statement-list.js",{"sha256":"bf3c41b0ac51a3d70b0d8304ffbdba2197f0c7d0420cb250fa3f4e734c5402a1","kind":"constCase","probes":0}],
  ["test/language/statements/const/syntax/with-initializer-default-statement-list.js",{"sha256":"a5c58e4897689a40e8d690a2da175ea86f5e120e106facd4eee318a24b226016","kind":"constDefault","probes":0}],
  ["test/language/statements/let/syntax/with-initialisers-in-statement-positions-case-expression-statement-list.js",{"sha256":"daee369ba68ff5a127ae512a16112100193e4d0ea749d78b4a266320228d86a6","kind":"letCase","probes":0}],
  ["test/language/statements/let/syntax/with-initialisers-in-statement-positions-default-statement-list.js",{"sha256":"d6003181bd437b2ca0ff3ea802d10067da486ff4407720ac1b810987e458b47a","kind":"letDefault","probes":0}],
  ["test/language/statements/let/syntax/without-initialisers-in-statement-positions-case-expression-statement-list.js",{"sha256":"629a92e4ddddc780e4becc9d836ecbda4208a36bcb2c44b02255f15b1a286db5","kind":"emptyCase","probes":0}],
  ["test/language/statements/let/syntax/without-initialisers-in-statement-positions-default-statement-list.js",{"sha256":"22baa8f7823dda66cfe47601a09c0143e583a0d50a676c666fb330d232b279a7","kind":"emptyDefault","probes":0}],
]);

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const complete = sameChecks(ctx,path,[]);
  return result => {
    assert.equal(result,undefined,path);
    complete();
    bindings(ctx,path,["x"],new Map());
    // A lexical binding leaked into the caller would prevent redeclaration.
    // The auxiliary realm runs the pinned Script before this separate probe.
    instrument(row,mode,spec,source,other => final => {
      assert.equal(final,undefined,path);
      bindings(other,path,["x"],new Map());
      assert.equal(new Script("let x=7; x").runInContext(other,{timeout:1000}),7,path);
      bindings(other,path,["x"],new Map());
    });
  };
});
