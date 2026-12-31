import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { sha256 } from "./inventory.mjs";

const path = "test/staging/sm/Function/function-name-for.js";
const profile = "functionNameFor";
const spec = Object.freeze({
  profile, dynamic:true,
  sha256:"3392e72686cc66f2f59476a835ca521067369ff075c5a364253080a61e2926a1"
});
const cases = new Map([[path,spec]]);
const gate = pinned(cases,new Map([[profile,{
  flags:["noStrict"], modes:["sloppy"], includes:[]
}]]));

export function verifyEval(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),true,row.path);
  return true;
}

// Digests of argument strings in direct-call order. Leave the eval
// reference untouched. Only the pinned original Script evaluates them.
const manifest = [
  "e3093a7bc54c67235abc748381813c0f2ae222768294df2cab69da92176854e3",
  "201092155f275a2e0437b980726032e4a93962368e071d3db017dcf2771812bd",
  "ffe6ba3163f2f88d37db9bfffa2720e986526ad4fae5980dae522784da9295ff",
  "b0f3a0bd690c61d343c6d9c56e896e42b5d7fd9a7acad57cb6e1167f6f701cdd",
  "46478e988fac82ce26f48d8335a4c4575fb4af32187684dc5a7c5181df9ca2a7",
  "f13f20bc80103212fc350ff3512e3cd55e9e646e6c1da5deb13565bd60473fc4",
  "2e01976210dcdf4da1580ff33742d622dbbb2bc9c4ff9931dd05fd3fecd59541",
  "e1cee5909928970af5449238598d55aa7f96e9a828cc151ad20e1e24889d4158",
  "83a210d5a2de41dce7f0068a0b395dd12110f71bffcac27fe200fbc64b1147c4",
  "535a54b236bbda6ac6f6a8ec7804d06dcefe5f161911141456c0a6af4a9962a0"
];
const expected = ["forInHead","named","forInHead","named","forInHead","named","forInHead","forInHead","forInHead","named"];
const table = [["function() {}",false],["function named() {}",true],["function*() {}",false],["function* named() {}",true],["async function() {}",false],["async function named() {}",true],["() => {}",false],["async () => {}",false],["class {}",false],["class named {}",true]];
const sites = [[0]];
const locals = ["forInHead"];

function verifyPlan(source) {
  const rows = [...source.matchAll(/\["([^"]*)", (true|false)\]/g)].map(
    ([,s,b]) => [s,b === "true"]);
  assert.deepEqual(rows,table,path);
  const templates = [...source.matchAll(/eval\(\x60([^\x60]*)\x60\)/g)].map(([,s]) => s);
  assert.equal(templates.length,sites.flat().length,path);
  const actual = sites.flatMap(group => rows.flatMap(([expression]) => group.map(site => {
    const parts = templates[site].split("$"+"{expr}");
    assert.equal(parts.length,2,path);
    return sha256(parts[0]+expression+parts[1]);
  })));
  assert.deepEqual(actual,manifest,path);
}

export const functionNameFor = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  verifyPlan(source);
  const direct = ctx.eval;
  for (const name of locals) assert.equal(name in ctx,false,path);
  const finish = sameChecks(ctx,path,expected.map(x => [x,x]));
  return result => {
    finish(result);
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,direct,path);
    assert.deepEqual(Array.from(ctx.exprs,pair => Array.from(pair)),table,path);
    assert.equal(ctx.expr,table.at(-1)[0],path);
    assert.equal(ctx.named,table.at(-1)[1],path);
    for (const name of locals) assert.equal(name in ctx,false,path);
  };
});
