import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const path = "test/staging/sm/Function/rest-parameter-names.js";
const profile = "functionRestNames";
const spec = Object.freeze({
  profile, dynamic: true,
  sha256: "d546424136a9f4b65eadf955d8df1168cd3faacaefa901a7a72ad00f043d7a19"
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

// Full manifest in source order. The loop iterates its own array literal.
const expectedSources = [
  "var q = (...yield) => yield + 42;",
  "function r(x, ...yield) { return x + yield; }",
  "var q = (...eval) => eval + 42;",
  "function r(x, ...eval) { return x + eval; }",
  "var q = (...let) => let + 42;",
  "function r(x, ...let) { return x + let; }"
];
const expectedValues = ["42","142","42","142","42","142","420","420","420"];

function sourcePlan(source) {
  const [loop] = source.matchAll(/\bfor\s*\(\s*var\s+badName\s+of\s+(\[[^\]]+\])\s*\)/g);
  assert.ok(loop,path);
  const names = JSON.parse(loop[1]);
  assert.deepEqual(names,["yield","eval","let"],path);
  const templates = Array.from(source.matchAll(/\beval\(`([^`]+)`\)/g),m => m[1]);
  assert.equal(templates.length,2,path);
  const texts = names.flatMap(n => templates.map(t => t.replaceAll("${badName}",n)));
  assert.deepEqual(texts,expectedSources,path);
}

export const functionRestNames = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  assert.equal(mode,"sloppy",path);
  sourcePlan(source);
  const original = ctx.eval;
  const error = ctx.SyntaxError;
  let reads = 0;
  let attempts = 0;
  let caught = 0;
  // Keep the intrinsic eval and the original lexical environments intact.
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(target,self,args) {
      assert.equal(attempts,0,path);
      const expected = expectedValues[reads++];
      assert.equal(typeof expected,"string",path);
      assert.deepEqual(Array.from(args),[expected,expected],path);
      return Reflect.apply(target,self,args);
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(target,self,args) {
      assert.equal(reads,expectedValues.length,path);
      assert.equal(attempts,caught,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],error,path);
      const current = ++attempts;
      const probe = new Proxy(args[1],{
        apply(call,receiver,xs) {
          assert.equal(xs.length,0,path);
          assert.equal(caught,current-1,path);
          assert.equal(ctx.eval,original,path);
          try {
            return Reflect.apply(call,receiver,xs);
          } catch (e) {
            assert.equal(Object.getPrototypeOf(e),error.prototype,path);
            ++caught;
            throw e;
          }
        }
      });
      return Reflect.apply(target,self,[error,probe]);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,original,path);
    assert.equal(reads,expectedValues.length,path);
    assert.equal(attempts,expectedSources.length,path);
    assert.equal(caught,attempts,path);
    for (const key of ["q","r","badName","badNames"]) {
      assert.equal(Object.hasOwn(ctx,key),false,path);
    }
  };
});
