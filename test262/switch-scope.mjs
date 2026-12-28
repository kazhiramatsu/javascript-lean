import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import assert from "node:assert/strict";
import { bindings, counters, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/switch/scope-lex-close-case.js",{"sha256":"02a26f8fa47665a6febce2ca1a81020c18a4b3b67893bb4b1c5c859ec9c4b090","kind":"close","probes":3}],
  ["test/language/statements/switch/scope-lex-close-dflt.js",{"sha256":"363332435ce19d0bf548bf1891aafd7886d4c9b1183b4ceec081b5f1a1edc882","kind":"closeDefault","probes":4}],
  ["test/language/statements/switch/scope-lex-open-case.js",{"sha256":"6fd3a3b591b9e7460904c1c3d4deca2181c8653ef432ead76fd680e8321a714b","kind":"open","probes":3}],
  ["test/language/statements/switch/scope-lex-open-dflt.js",{"sha256":"f8907fb43727ef2796d891d274b4637e874cfbced74c1065bd131289c8cbb214","kind":"openDefault","probes":2}],
  ["test/language/statements/switch/scope-var-none-case.js",{"sha256":"9c78d35d1aafb6b3e55800661a4ad178eace890c43582dc8cddbb376b85c4c49","kind":"eval","probes":5}],
  ["test/language/statements/switch/scope-var-none-dflt.js",{"sha256":"020a47060232672db3fe6de79c49e75a875b5749964f616f63f25a9f4aab92cb","kind":"evalDefault","probes":4}],
  ["test/language/statements/switch/syntax/redeclaration/var-name-redeclaration-attempt-with-var.js",{"sha256":"5f51d9c3390aac9fdbb887b7e4c915e5141a2f2d66e5cc7c76830cd23ed701a7","kind":"bare","probes":0}],
]);


const dynamic = new Map([...cases].filter(([,s]) => s.kind.startsWith("eval")));
const ordinary = new Map([...cases].filter(([path]) => !dynamic.has(path)));

export function permitsEval(row) {
  return dynamic.has(row.path) && dynamic.get(row.path).sha256 === row.sha256 &&
    row.modes.length === 1 && row.modes[0] === "sloppy";
}

function plan(kind) {
  const a = "outside", b = "inside";
  switch (kind) {
    case "close":
      return {probes:{probe1:b,probe2:b},x:a,
        checks:[[b,b,"from first \x60case\x60 clause"],[b,b,"from second \x60case\x60 clause"],[a,a]]};
    case "closeDefault":
      return {probes:{probeDefault:b,probeDefaultBeforeCase:b,probeCase:b},x:a,
        checks:[[b,b,"from lone \x60default\x60 clause\x60"],[a,a],
          [b,b,"from \x60default\x60 clause preceding \x60case\x60 clause"],
          [b,b,"from \x60case\x60 clause following \x60default\x60 clause"]]};
    case "open":
      return {probes:{probeExpr:a,probeSelector:b,probeStmt:b},x:a,
        checks:[[a,a],[b,b,'reference from "selector" Expression'],[b,b,"reference from Statement position"]]};
    case "openDefault":
      return {probes:{probeExpr:a,probeStmt:b},x:a,checks:[[a,a],[b,b]]};
    case "eval":
      return {probes:{probeBefore:3,probeExpr:3,probeSelector:3,probeStmt:3},x:3,writes:[1,2,3],
        checks:[[3,3,"reference preceding statement"],[3,3,"reference from first Expression"],
          [3,3,'reference from "selector" Expression'],[3,3,"reference from Statement position"],
          [3,3,"reference following statement"]]};
    case "evalDefault":
      return {probes:{probeBefore:2,probeExpr:2,probeStmt:2},x:2,writes:[1,2],
        checks:[[2,2,"reference preceding statment"],[2,2,"reference from Expression position"],
          [2,2,"reference from Statement position"],[2,2,"reference following statement"]]};
    case "bare":
      return {probes:{},checks:[]};
    default: assert.fail(kind);
  }
}

function evalTrace(row,mode,spec,source,expected) {
  const {path} = row;
  assert.ok(permitsEval(row),path);
  assert.equal(mode,"sloppy",path);
  assert.equal(sha256(source),spec.sha256,path);
  // Do not replace direct eval with a Proxy. Observe accesses to its
  // caller variable through a separate realm only after all gates.
  const ctx = scriptContext({codeGeneration:{strings:true,wasm:false}});
  new Script("const assert={sameValue(a,b){if(!Object.is(a,b))throw new Error()}};")
    .runInContext(ctx,{timeout:1000});
  const ops = expected.writes.map(x => ["set","x",x]);
  for (let i=0;i<expected.checks.length;++i) ops.push(["get","x",expected.x]);
  const done = counters(ctx,path,["x"],ops);
  const result = new Script(source,{filename:path}).runInContext(ctx,{timeout:1000});
  assert.equal(result,undefined,path);
  done();
}

function install(ctx,row,mode,spec,source) {
  const {path} = row, expected = plan(spec.kind);
  const names = ["probe1","probe2","probeDefault","probeDefaultBeforeCase","probeCase",
    "probeExpr","probeSelector","probeStmt","probeBefore","x","f"];
  if (expected.writes) assert.ok(permitsEval(row),path);
  for (const name of names) assert.equal(name in ctx,false,path);
  assert.equal(expected.checks.length,spec.probes,path);
  const checked = sameChecks(ctx,path,expected.checks);
  const clean = noFailure(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    checked();
    clean();
    const globals = new Map(),seen = new Set();
    if (spec.kind === "bare") globals.set("f",undefined);
    else {
      assert.equal(new Script("x").runInContext(ctx,{timeout:1000}),expected.x,path);
      if (expected.writes) globals.set("x",expected.x);
    }
    for (const [name,value] of Object.entries(expected.probes)) {
      const fn = ctx[name];
      assert.equal(typeof fn,"function",path);
      assert.equal(fn.length,0,path);
      assert.equal(fn.name,name,path);
      assert.ok(!seen.has(fn),path);
      seen.add(fn);
      globals.set(name,fn);
      assert.equal(new Script(name+"()").runInContext(ctx,{timeout:1000}),value,path);
    }
    bindings(ctx,path,names,globals);
    if (expected.writes) evalTrace(row,mode,spec,source,expected);
  };
}

export const switchScope = makeObserver(ordinary,install);
export const switchScopeEval = makeObserver(dynamic,install);
