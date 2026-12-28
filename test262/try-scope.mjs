import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/scope-catch-block-lex-close.js",{"sha256":"fa1700a3681c2465a04ddbbc13de1e935141df11fac87fd0f2664f984529959f","kind":"block","probes":2}],
  ["test/language/statements/try/scope-catch-block-lex-open.js",{"sha256":"42319b1be452506a22e7a0eadac1faab682d01bb4001dc80598a4b83cdd4e7eb","kind":"open","probes":2}],
  ["test/language/statements/try/scope-catch-block-var-none.js",{"sha256":"e03341dbecc5e42d143d987d276fbebb393de66eef5f6cae2c9422561632558f","kind":"var","probes":3}],
  ["test/language/statements/try/scope-catch-param-lex-close.js",{"sha256":"20ba352993b7db28840ccf0d28b975342c1cfd4e56cd55a1af6411eaf4e52954","kind":"parameter","probes":2}],
  ["test/language/statements/try/scope-catch-param-lex-open.js",{"sha256":"c80453a867bc4729bdb91a1602bbddded735c6d311ae77602342620c348d1526","kind":"pattern","probes":3}],
  ["test/language/statements/try/scope-catch-param-var-none.js",{"sha256":"72dd10a432cdc5ce43e143fd48022efcd43d912926c572901ed6a37691680c2b","kind":"eval","probes":5}],
]);

const evalCases=new Map([...cases].filter(([,s])=>s.kind==="eval"));
const ordinary=new Map([...cases].filter(([,s])=>s.kind!=="eval"));

export function permitsEval(row) {
  return evalCases.has(row.path) && row.sha256===evalCases.get(row.path).sha256 &&
    row.modes.length===1 && row.modes[0]==="sloppy";
}

function expected(kind) {
  switch(kind) {
    case "parameter":
    case "block":
      return {x:"outside",probes:{probe:"inside"},checks:[["outside","outside"],["inside","inside"]],
        writes:["outside"],reads:1};
    case "open":
      return {x:"outside",probes:{probeParam:"outside",probeBlock:"inside"},
        checks:[["outside","outside"],["inside","inside"]]};
    case "var":
      return {x:2,probes:{probeBefore:2,probeInside:2},writes:[1,2],reads:3,
        checks:[[2,2,"reference preceding statement"],[2,2,"reference within statement"],
          [2,2,"reference following statement"]]};
    case "pattern":
      return {x:"outside",probes:{probeBefore:"outside",probeTry:"outside",probeParam:"inside"},
        writes:["outside"],reads:2,checks:[["outside","outside"],["outside","outside"],["inside","inside"]]};
    case "eval":
      return {x:4,probes:{probeBefore:4,probeTry:4,probeParam:4,probeBlock:4},writes:[1,2,3,4],reads:5,
        checks:[[4,4,"reference preceding statement"],[4,4,"reference from "+"\x60try\x60"+" block"],
          [4,4,"reference within CatchParameter"],[4,4,"reference from "+"\x60catch\x60"+" block"],
          [4,4,"reference following statement"]]};
    default: assert.fail(kind);
  }
}

function effects(row,mode,spec,source,plan) {
  if (!plan.writes) return;
  const {path}=row,ops=plan.writes.map(x=>["set","x",x]);
  for(let i=0;i<plan.reads;i++) ops.push(["get","x",plan.x]);
  function setup(ctx) {
    const complete=counters(ctx,path,["x"],ops);
    return result=>{assert.equal(result,undefined,path);complete();};
  }
  if(spec.kind!=="eval") return instrument(row,mode,spec,source,setup);
  // Recheck all gates before creating the only extra eval-enabled realm.
  assert.ok(permitsEval(row),path);
  assert.equal(mode,"sloppy",path);
  assert.equal(sha256(source),spec.sha256,path);
  const ctx=scriptContext({codeGeneration:{strings:true,wasm:false}});
  new Script("const assert={sameValue(a,b){if(!Object.is(a,b))throw new Error()}};")
    .runInContext(ctx,{timeout:1000});
  const complete=setup(ctx);
  complete(new Script(source,{filename:path}).runInContext(ctx,{timeout:1000}));
}

function install(ctx,row,mode,spec,source) {
  const {path}=row,plan=expected(spec.kind);
  if(spec.kind==="eval") assert.ok(permitsEval(row),path);
  const names=["_","x","probe","probeBefore","probeInside","probeTry","probeParam","probeBlock"];
  for(const key of names) assert.equal(key in ctx,false,path);
  assert.equal(plan.checks.length,spec.probes,path);
  const checked=sameChecks(ctx,path,plan.checks),passed=noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    checked();
    passed();
    const bound=new Map(),seen=new Set();
    if(spec.kind!=="open") bound.set("x",plan.x);
    for(const [key,want] of Object.entries(plan.probes)) {
      const f=ctx[key];
      assert.equal(typeof f,"function",path);
      assert.equal(f.length,0,path);
      assert.equal(f.name,key,path);
      assert.equal(seen.has(f),false,path);
      seen.add(f);
      bound.set(key,f);
      assert.equal(new Script(key+"()").runInContext(ctx,{timeout:1000}),want,path);
    }
    bindings(ctx,path,names,bound);
    assert.equal(new Script("x").runInContext(ctx,{timeout:1000}),plan.x,path);
    effects(row,mode,spec,source,plan);
  };
}

export const tryScope=makeObserver(ordinary,install);
export const tryScopeEval=makeObserver(evalCases,install);
