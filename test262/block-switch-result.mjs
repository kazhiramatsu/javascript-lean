import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { bindings, noFailure } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/block-scope/syntax/function-declarations/in-statement-position-case-expression-statement-list.js",{"sha256":"88abe3f158cca8986dcac1ee53a1b70e374fd8627a0cbcf9bb48391dd922e853","kind":"selected"}],
  ["test/language/block-scope/syntax/function-declarations/in-statement-position-default-statement-list.js",{"sha256":"eb2eb379a08dda274c344910a5cda5e76a9026c7869f527d4cef49568ecf5069","kind":"fallback"}],
]);

// Diagnostic only. A change in the sloppy result must be reviewed.
// The original tests have no source assertion about completion.
function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const label = path + " [" + mode + ", " + spec.kind + "]";
  const names = ["f","x","g"];
  for (const x of names) assert.equal(x in ctx,false,label);
  const proto = ctx.Function.prototype;
  const objectProto = ctx.Object.prototype;
  const clean = noFailure(ctx,label);
  return result => {
    clean();
    if (mode === "strict") {
      assert.equal(result,undefined,label);
      bindings(ctx,label,names,new Map());
      return;
    }
    assert.equal(mode,"sloppy",label);
    const d = Object.getOwnPropertyDescriptor(ctx,"g");
    assert.ok(d && Object.hasOwn(d,"value"),label);
    const g = d.value;
    assert.equal(typeof g,"function",label);
    assert.equal(Object.getPrototypeOf(g),proto,label);
    expectData(label,g,"name","g",false,false,true);
    expectData(label,g,"length",0,false,false,true);
    expectData(label,g,"prototype",g.prototype,true,false,false);
    assert.equal(Object.getPrototypeOf(g.prototype),objectProto,label);
    expectData(label,g.prototype,"constructor",g,true,false,true);
    bindings(ctx,label,names,new Map([["g",g]]));
    assert.equal(result,g,label + " completion must be identical to the published object");
  };
}

export function validateSwitch(row) {
  const {path} = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.includes,row.flags,row.modes,row.features,row.harness],
    ["positive",null,[],[],["sloppy","strict"],[],["assert.js","sta.js"]],path);
  return spec;
}

export function observeSwitch(selection,harness) {
  if (!selection.length) return 0;
  assert.equal(selection.length,cases.size);
  const checked = new Set();
  let observations = 0;
  for (const {row,source} of selection) {
    const spec = validateSwitch(row);
    const {path} = row;
    assert.ok(!checked.has(path),path);
    checked.add(path);
    assert.equal(sha256(source),spec.sha256,path);
    for (const mode of row.modes) {
      const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
      for (const file of row.harness) {
        const helper = harness.get(file);
        assert.equal(typeof helper,"string",file);
        new Script(helper,{filename:file}).runInContext(ctx,{timeout:1000});
      }
      const verify = monitor(ctx,row,mode,spec);
      const script = new Script((mode === "strict" ? '"use strict";\n' : "") + source,{filename:path});
      verify(script.runInContext(ctx,{timeout:1000}));
      observations++;
    }
  }
  return observations;
}
