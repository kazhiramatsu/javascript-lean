import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { sha256 } from "./inventory.mjs";

const path = "test/staging/sm/Function/function-name-property.js";
const profile = "functionNameProperty";
const spec = Object.freeze({
  profile, dynamic:true,
  sha256:"f55ee0c3b08d8964c1e24dfa50269735bc1d345ead746165d552fc9b4f67905b"
});
const cases = new Map([[path,spec]]);
const gate = pinned(cases,new Map([[profile,{
  flags:[], modes:["sloppy","strict"], includes:[]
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
  "085cc659be0678ec6ade4fac84239b745a73c38933ee2f12cb8dc60130296f47",
  "2a3c31b0b7f1420e9cb65d0b2de25979668b4631ff051182837640aafa3c74fb",
  "47e4191d922d1d36e50168dea8bcf39f3bdcd327fd84dbd787f18025c2ed00fe",
  "027346c59e92ee8ace86a8db6dd063a82e65a02a40a8762c3b5529e475b68288",
  "e235f5ff43d39ea9edffeeb0bdb634f786d0a2cde5e234d7e9e89bb32e4eba26",
  "e2bbb158744f6548e52a351a82ec3a547058b45ddf55965bdf166bb52f612eed",
  "0bd5dbc17e700132b6dd5c43176c5d54dab00cf4d1cc5fc478f2384294b14c94",
  "3db3ae9a3ae6660771ee18da2fffebdeb1cdbc5595edb89de1bfe6a7aba69c44",
  "4ded795bd75882b75bfd38536c7020324ff948de42da2cc6d8e1165f0b3142c2",
  "da83464acbafd7f57aa05cd624ebc660b2ce2aab90693cc88432389dfb840664"
];
const hints = ["prop","literal","","5","0.4","[Symbol.iterator]","[foo]","[]","","/a/"];
const table = [["function() {}",false],["function named() {}",true],["function*() {}",false],["function* named() {}",true],["async function() {}",false],["async function named() {}",true],["() => {}",false],["async () => {}",false],["class {}",false],["class named {}",true]];
const expected = table.flatMap(([,named]) => [...hints.map(x=>named ? 'named' : x),'']);
const locals = ["obj"];

function verifyPlan(source) {
  const rows = [...source.matchAll(/\["([^"]*)", (true|false)\]/g)].map(
    ([,s,b]) => [s,b === "true"]);
  assert.deepEqual(rows,table,path);
  const templates = [...source.matchAll(/eval\(\x60([^\x60]*)\x60\)/g)].map(([,s]) => s);
  assert.equal(templates.length,1,path);
  const parts = templates[0].split("$"+"{expr}");
  assert.equal(parts.length,11,path);
  assert.deepEqual(rows.map(([expr])=>sha256(parts.join(expr))),manifest,path);
  assert.equal(expected.length,110,path);
}

export const functionNameProperty = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  verifyPlan(source);
  const direct = ctx.eval;
  // Observe the two environmental preconditions before the input runs.
  const pattern = new ctx.RegExp("a");
  assert.equal(pattern.source,"a",path);
  assert.equal(ctx.String(pattern),"/a/",path);
  const inherited = ctx.Object.getOwnPropertyDescriptor(ctx.Object.prototype,"__proto__");
  assert.equal(typeof inherited?.get,"function",path);
  const literal = ctx.Object.create(ctx.Function.prototype);
  assert.equal(Reflect.apply(inherited.get,literal,[]),ctx.Function.prototype,path);
  for (const name of locals) assert.equal(name in ctx,false,path);
  const finish = sameChecks(ctx,path,expected.map(x => [x,x]));
  return result => {
    finish(result);
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,direct,path);
    assert.deepEqual(Array.from(ctx.exprs,pair => Array.from(pair)),table,path);
    const symbols = [ctx.fooSymbol,ctx.emptySymbol,ctx.undefSymbol];
    assert.equal(symbols.every(x=>typeof x==="symbol"),true,path);
    assert.equal(new Set([...symbols,ctx.Symbol.iterator]).size,4,path);
    assert.deepEqual(symbols.map(s=>s.description),["foo","",undefined],path);
    assert.equal(ctx.expr,table.at(-1)[0],path);
    assert.equal(ctx.named,table.at(-1)[1],path);
    for (const name of locals) assert.equal(name in ctx,false,path);
  };
});
