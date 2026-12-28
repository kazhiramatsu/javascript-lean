import assert from "node:assert/strict";
import { bindings, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/debugger/statement.js",{"sha256":"aae1662335c1f45173a73070e41b92d9152955b9282eaf91eecdff93a3998db2","kind":"skipped","probes":0}],
  ["test/language/statements/empty/S12.3_A1.js",{"sha256":"f68fd54506cdb1de3a13a874d23a487e621aef1ff112eb72d46a452b7f183fae","kind":"empty","probes":0}],
  ["test/language/statements/let/syntax/escaped-let.js",{"sha256":"2a474ef629cb8a7910f1ae24e3784c86713fc46d706d888ec79ec5f32727347f","kind":"escaped","probes":0}],
]);


function observe(ctx,row,mode,spec) {
  const {path} = row;
  const names = ["a","let"];
  bindings(ctx,path,names,new Map());
  const initial = Reflect.ownKeys(ctx);
  return value => {
    // An empty statement retains the previous completion. An initially
    // false while exits with an explicit undefined value in both modes.
    const carry = spec.kind === "empty" && mode === "strict";
    assert.equal(value,carry ? "use strict" : undefined,path);
    if (spec.kind === "escaped") {
      assert.equal(mode,"sloppy",path);
      bindings(ctx,path,["a"],new Map([["a",undefined]]));
      const d = Object.getOwnPropertyDescriptor(ctx,"let");
      assert.ok(d && d.writable && d.enumerable && d.configurable,path);
      assert.equal(d.value,0,path);
      const added = Reflect.ownKeys(ctx).filter(x => !initial.includes(x));
      assert.deepEqual(added,["a","let"],path);
    } else {
      assert.deepEqual(Reflect.ownKeys(ctx),initial,path);
    }
  };
}

export const statementTrail = makeObserver(
  new Map([...cases].filter(([,s]) => s.kind !== "escaped")),observe);
export const statementTrailSloppy = makeObserver(
  new Map([...cases].filter(([,s]) => s.kind === "escaped")),observe);
