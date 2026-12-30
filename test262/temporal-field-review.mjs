// A development report for Temporal conversion order. No proof receipts.
// Always keep the original Script completion separate from the supplementary
// per-assertion trace. The latter intentionally continues past mismatches.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { fileURLToPath } from "node:url";
import { isAbsolute } from "node:path";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { temporalNode } from "./temporal.mjs";
import { scriptContext } from "./realm.mjs";

const file = fileURLToPath(import.meta.url);
const names = ["PlainDate","PlainDateTime","PlainMonthDay","PlainYearMonth","ZonedDateTime"];
const paths = names.flatMap(f =>
  ["calendarresolvefields-error-ordering","monthcode-invalid",...(f==="PlainMonthDay" ? [] : ["month-code-wrong-type"])]
    .map(stem=>"test/built-ins/Temporal/"+f+"/from/"+stem+".js"));

export function fieldReview(inv) {
  const exe = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(exe && isAbsolute(exe));
  const selected = paths.map(path=>{
    const row = inv.files.get(path);
    assert.deepEqual(row.includes,[],path);
    assert.deepEqual(row.features,["Temporal"],path);
    assert.deepEqual(row.flags,[],path);
    assert.deepEqual(row.modes,["sloppy","strict"],path);
    return {row,source:inv.read(row),helpers:row.harness.map(h=>[h,inv.harness.get(h)])};
  });
  const result = JSON.parse(execFileSync(exe,["--unhandled-rejections=strict",file],{
    input:JSON.stringify(selected),encoding:"utf8",timeout:60000,
  }));
  assert.equal(result.node,temporalNode);
  assert.equal(result.rows.length,paths.length*2);
  return result;
}

function inspect({row,source,helpers},mode) {
  const path = row.path;
  const init = () => {
    const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const [name,text] of helpers) new Script(text,{filename:name}).runInContext(ctx,{timeout:1000});
    return ctx;
  };
  const script = new Script((mode==="strict" ? '"use strict";\n' : "")+source,{filename:path});
  const original = init();
  let first = null;
  try { script.runInContext(original,{timeout:3000}); }
  catch (err) {
    assert.equal(err.constructor,original.Test262Error,path);
    first = err.message;
  }
  const ctx = init(), observations = [];
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(_fn,_self,[type,run,message]){
    assert.ok(type === ctx.RangeError || type === ctx.TypeError,path);
    let name = "normal";
    try { run(); }
    catch (err) {
      assert.ok(err.constructor===ctx.RangeError || err.constructor===ctx.TypeError,path);
      name = err.constructor.name;
    }
    observations.push({number:observations.length+1,want:type.name,got:name,message});
  }});
  script.runInContext(ctx,{timeout:3000});
  const mismatches = observations.filter(x=>x.want!==x.got);
  assert.ok(observations.length>0,path);
  assert.equal(mismatches.length===0,first===null,path);
  return {path,sha256:row.sha256,mode,first,assertions:observations.length,mismatches};
}

if (process.argv[1]===file) {
  assert.equal(process.version,temporalNode);
  const items = JSON.parse(readFileSync(0,"utf8"));
  assert.deepEqual(items.map(c=>c.row.path),paths);
  const rows = items.flatMap(c=>c.row.modes.map(mode=>inspect(c,mode)));
  console.log(JSON.stringify({schema:"js-lean.temporal-field-review/1",node:process.version,rows}));
}
