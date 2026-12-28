import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { temporalNode } from "./temporal.mjs";

// ECMA-262 (2025) 22.2.2.7.3–4. In a Unicode group that adds i, a
// non-ASCII pattern character can fold to an ASCII character. The primary
// runtime misses this in one direction. Neither engine is a proof premise.
const entry = fileURLToPath(import.meta.url);
const ids = ["scope_new", "scope_long", "scope_reverse", "scope_global"];
const primary = "v25.2.1";

export function observations() {
  const file = new URL("../tests/Test262RegExpFoldVersions.lean",import.meta.url);
  const data = readFileSync(file,"utf8");
  const programs = [...data.matchAll(/^theorem (\w+) : checked r#"(.*)"# = some true := by kernel_rfl$/gm)];
  assert.deepEqual(programs.map(m => m[1]),ids);
  const rows = [];
  for (const [,id,source] of programs) for (const strict of [false,true]) {
    const ctx = scriptContext({ codeGeneration:{ strings:false, wasm:false } });
    const values = [];
    ctx.assert = x => values.push(x);
    new Script((strict ? '"use strict";\n' : "") + source,{ filename:id })
      .runInContext(ctx,{ timeout:1000 });
    rows.push({id,strict,values});
  }
  return {node:process.version,rows};
}

export function validateFolding(a,b) {
  assert.equal(a.node,primary);
  assert.equal(b.node,temporalNode);
  const expected = legacy => ids.flatMap(id => [false,true].map(strict => ({
    id,strict,values:[!(legacy && (id === "scope_new" || id === "scope_long")),true,true]
  })));
  assert.deepEqual(a.rows,expected(true));
  assert.deepEqual(b.rows,expected(false));
  return {primary:a.node,secondary:b.node,observations:a.rows.length + b.rows.length,
    primaryDifferences:a.rows.filter(({values}) => !values.every(Boolean)).length};
}

export function compareFolding() {
  const runtime = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(runtime && isAbsolute(runtime),"missing second runtime for Unicode case folding");
  const other = execFileSync(runtime,[entry],{encoding:"utf8",timeout:15000,
    env:{ ...process.env,NODE_OPTIONS:"",NODE_PATH:"" }});
  return validateFolding(observations(),JSON.parse(other));
}

if (process.argv[1] === entry) console.log(JSON.stringify(observations()));
