import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/for/S12.6.3_A1.js",{"sha256":"49fb55170b132da7bf194ea2da7049bf36c6de928fdfeda14fa52ffd640c78ba","kind":"count","writes":102}],
  ["test/language/statements/for/S12.6.3_A2.1.js",{"sha256":"61c2d3a6094b1a0c0f0223cd34261d1a5c37d526b172de1c429965762df94f56","kind":"initThenChange","writes":0}],
  ["test/language/statements/for/S12.6.3_A2.2.js",{"sha256":"e7b43b3864e361b11eb90805f68cced897bab35d67fcdb212066d3bf56c1ec89","kind":"initOnly","writes":0}],
  ["test/language/statements/for/S12.6.3_A2.js",{"sha256":"2fc26b0e765819afc8615803d3ffeefba52a999f177168e8c9dd6199d40442ca","kind":"initThenTest","writes":0}],
  ["test/language/statements/for/S12.6.3_A3.js",{"sha256":"4058c6e381f921b91a7111b3d341e939cf029b9f31e565c0f6710d7cbdd59a26","kind":"test","writes":2}],
  ["test/language/statements/for/S12.6.3_A6.js",{"sha256":"a1b5e07439764e7196846f137c35941567fbdb98061dcd6c497d92824686c741","kind":"change","writes":1}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorClassicForTrap,
};

const counter = "__in__for";
const declared = "in_for";
const first = "__in__NotInExpression__";
const second = "__in__NotInExpression__2";
const names = [counter,declared,first,second];

function globals(kind) {
  switch (kind) {
    case "count": return new Map([[counter,101]]);
    case "initThenChange":
    case "initOnly": return new Map();
    case "initThenTest": return new Map([[declared,undefined]]);
    case "test": return new Map([[first,"checked"],[second,"passed"],[counter,undefined]]);
    case "change": return new Map([[counter,"reached"]]);
    default: throw new Error("unexpected throwing loop");
  }
}

// This separate store records only the admitted global reads/writes.
// No Error hook can observe a caught primitive. Its exact value is
// checked by the actual Script's catch guard and the Lean certificate.
function trace(kind) {
  if (kind === "count") {
    const events = [["set",counter,0]];
    for (let i=0;i<101;i++) events.push(["get",counter,i],["set",counter,i+1]);
    events.push(["get",counter,101]);
    return events;
  }
  if (kind === "test") return [
    ["set",first,"checked"],["set",second,"passed"],
    ["get",first,"checked"],["get",second,"passed"],["get",counter,undefined],
  ];
  if (kind === "change") return [["set",counter,"reached"],["get",counter,"reached"]];
  if (kind === "initThenTest") return [["get",declared,undefined]];
  return [];
}

function record(source,path,mode,spec,bindings) {
  const expected = trace(spec.kind);
  if (!expected.length) return;
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  new Script("class Test262Error extends Error {}").runInContext(ctx,{ timeout:1000 });
  const events = [];
  for (const name of bindings.keys()) {
    let value;
    Object.defineProperty(ctx,name,{
      enumerable:true,configurable:true,
      get() { events.push(["get",name,value]);return value; },
      set(next) { events.push(["set",name,next]);value = next; }
    });
  }
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{ filename:path }).runInContext(ctx,{ timeout:1000 });
  assert.equal(result,undefined,path);
  assert.equal(events.filter(([action]) => action === "set").length,spec.writes,path);
  assert.deepEqual(events,expected,path);
}

function monitorClassicForTrap(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  const expected = globals(spec.kind);
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(Object.hasOwn(ctx,"e"),false,path);
    for (const name of names) {
      const descriptor = Object.getOwnPropertyDescriptor(ctx,name);
      assert.equal(Boolean(descriptor),expected.has(name),path);
      if (!descriptor) continue;
      assert.equal(descriptor.writable,true,path);
      assert.equal(descriptor.value,expected.get(name),path);
    }
    record(source,path,mode,spec,expected);
  };
}
