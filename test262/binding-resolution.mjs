// Resolution of a var initializer in a with environment, ES2025 §14.3.2.1.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { temporalNode } from "./temporal.mjs";

export const bindingPath = "test/language/statements/variable/binding-resolution.js";
export const bindingMessage = "Expected SameValue(«undefined», «true») to be true";
const sha = "9afe8b6819631896698a0552df50d750ddfa6803429ed99c6d8b13b8680cee79";
const entry = fileURLToPath(import.meta.url);

function snapshot(ctx) {
  const property = o => {
    const d = Object.getOwnPropertyDescriptor(o,"test262id");
    if (d === undefined) return null;
    assert.ok("value" in d);
    return { ...d, value: d.value === undefined ? "undefined" : d.value };
  };
  return { local:property(ctx.obj), global:property(ctx) };
}

export function recordBinding({source,helpers}) {
  assert.equal(createHash("sha256").update(source).digest("hex"),sha);
  const ctx = scriptContext({ codeGeneration:{ strings:false, wasm:false } });
  for (const [filename,text] of helpers)
    new Script(text,{filename}).runInContext(ctx,{timeout:1000});
  let message = null;
  try { new Script(source,{filename:bindingPath}).runInContext(ctx,{timeout:1000}); }
  catch (error) {
    assert.ok(error instanceof ctx.Test262Error && error.constructor === ctx.Test262Error);
    message = error.message;
  }
  const controls = ["var test262id = false", "test262id = delete obj.test262id",
      "var test262id = delete obj.test262id"].map(action => {
    const fresh = scriptContext({ codeGeneration:{ strings:false, wasm:false } });
    new Script("var test262id, obj = { test262id: 3 }; with (obj) { " + action + " }")
      .runInContext(fresh,{timeout:1000});
    return snapshot(fresh);
  });
  return {node:process.version,message,...snapshot(ctx),controls};
}

export function compareBinding(inventory) {
  const row = inventory.files.get(bindingPath);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.modes,row.includes,row.harness,row.sha256],
    ["positive",null,["noStrict"],[],["sloppy"],[],["assert.js","sta.js"],sha]);
  const task = {source:inventory.read(row),helpers:row.harness.map(n => [n,inventory.harness.get(n)])};
  const runtime = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(runtime && isAbsolute(runtime));
  const second = execFileSync(runtime,[entry],{encoding:"utf8",timeout:15000,input:JSON.stringify(task),
    env:{ ...process.env,NODE_OPTIONS:"",NODE_PATH:"" }});
  const results = [recordBinding(task),JSON.parse(second)];
  console.error("Binding comparison",JSON.stringify(results));
  assert.deepEqual(results.map(x=>x.node),["v25.2.1",temporalNode]);
  return results;
}

if (process.argv[1] === entry)
  console.log(JSON.stringify(recordBinding(JSON.parse(readFileSync(0,"utf8")))));
