import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/literals/string/mongolian-vowel-separator-eval.js",{"sha256":"f5f093528822b336757025357245c4d65173b9a9100d3dc9c683936463a6ddeb","profile":"stringLineEval","kind":"mvs","probes":1,"dynamic":true}],
  ["test/language/types/string/S8.4_A7.1.js",{"sha256":"228dd9e2129e52f8108cb55eead776c44d61170777d113b54ed2c01050fdfc63","profile":"stringLineEval","kind":"lf","probes":1,"dynamic":true}],
  ["test/language/types/string/S8.4_A7.2.js",{"sha256":"399b5687918d6a12ea7ec742618aaf2f48c1086e1866eb456d67f63ba0ca5558","profile":"stringLineEval","kind":"cr","probes":1,"dynamic":true}],
  ["test/language/types/string/S8.4_A7.3.js",{"sha256":"3a02ff865aa86e284f730b4c2881e0a7202133768955d6b26fd0dc818398fc78","profile":"stringLineEval","kind":"ls","probes":1,"dynamic":true}],
  ["test/language/types/string/S8.4_A7.4.js",{"sha256":"d02a352fca50b66152b6d05e70d2c8b8d41461d5ed72edb21dd0053edeb9f408","profile":"stringLineEval","kind":"ps","probes":1,"dynamic":true}],
]);

const profiles = new Map([["stringLineEval",{flags:[],modes:["sloppy","strict"]}]]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);

const names = ["x","asdf","ghjk"];
function unbound(ctx,path) {
  for (const name of names) assert.equal(name in ctx,false,path);
}

function untouched(ctx,path) {
  unbound(ctx,path);
  let reads = 0, writes = 0;
  for (const name of ["ghjk","x"]) {
    Object.defineProperty(ctx,name,{
      configurable:true,
      get() { reads++; return 1; },
      set() { writes++; }
    });
  }
  const expected = ctx.ReferenceError;
  const probes = literalProbes(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    probes.throws(expected);
    probes.finish(1);
    assert.equal(reads,0,path);
    assert.equal(writes,0,path);
  };
}

export const stringLineEval = makeObserver(cases,(ctx,row,mode,spec,source) => {
  requireSource(row,spec,source);
  const path = row.path;
  unbound(ctx,path);
  const expected = ctx.ReferenceError, original = ctx.eval;
  const probes = literalProbes(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,original,path);
    assert.equal(ctx.ReferenceError,expected,path);
    unbound(ctx,path);
    if (spec.kind === "mvs") {
      probes.same("\u180e");
    } else {
      probes.throws(expected);
      trace(row,mode,spec,source,t => untouched(t,path));
    }
    probes.finish(spec.probes);
  };
});
