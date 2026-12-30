import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings, sameChecks } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/directive-prologue/10.1.1-11-s.js",{"sha256":"d205bdef92f022ab6d449c266223c4b66419ee3ac4817cdb5e343bbd17d8af95","kind":"catch","probes":3,"profile":"directiveEval","dynamic":true,"body":null}],
  ["test/language/directive-prologue/10.1.1-12-s.js",{"sha256":"86f32adba1eaa1cfecde07207b04e7cdf8256f362f944834b81efafa8154d525","kind":"eval","probes":2,"profile":"directiveEval","dynamic":true,"body":null}],
  ["test/language/directive-prologue/10.1.1-13-s.js",{"sha256":"07b03b00a60001d983c473c8f95d551c8831d69198e7c2efd0a4d610c8522a22","kind":"eval","probes":2,"profile":"directiveEval","dynamic":true,"body":null}],
  ["test/language/directive-prologue/10.1.1-29-s.js",{"sha256":"b99bf3876269864e4ed29ff3a8e53d2a2711707d0c3060e84f8fa76e3ba1d99c","kind":"isolated","probes":0,"profile":"directiveEval","dynamic":true,"body":"eval('public = 1;');"}],
  ["test/language/directive-prologue/10.1.1-30-s.js",{"sha256":"733b2cced50c57ee26b7afbe098228acf32e1826259914070028bf1038da3019","kind":"compiled","probes":1,"profile":"directiveEval","dynamic":true,"body":"'use strict'; eval('public = 1;');"}],
  ["test/language/directive-prologue/10.1.1-31-s.js",{"sha256":"0935bc4ea0ac8ba3b6303c29bb5970dfe076af425981e660b4cff3c641ababdd","kind":"assigned","probes":2,"profile":"directiveEval","dynamic":true,"body":"eval('public = 1;'); 'use strict'; anotherVariable = 2;"}],
  ["test/language/directive-prologue/10.1.1-32-s.js",{"sha256":"baef0883b80956c8e941a62ba59e60a08fcff5df826537d2e3f95525950cfcb9","kind":"assigned","probes":2,"profile":"directiveEval","dynamic":true,"body":"eval('public = 1;'); anotherVariable = 2; 'use strict';"}],
  ["test/language/directive-prologue/10.1.1-8-s.js",{"sha256":"4bea426e515e2ab3c3c6a39cc101ada275d965f656cbae7f2c05ac3deb310708","kind":"inherits","probes":1,"profile":"directiveEval","dynamic":true,"body":null}],
]);

const profiles = new Map([
  ["directiveEval",{flags:["noStrict"],modes:["sloppy"]}],
]);
export const { permitsEval, verifyEval, requireSource } = pinned(cases,profiles);

// No wrapping of the eval binding. A wrapper would make the call indirect.
// The source-only direct calls are checked at their observable boundaries.
function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const path = row.path;
  const { kind,body } = spec;
  const originalEval = ctx.eval;
  const Syntax = ctx.SyntaxError;
  const C = ctx.Function;
  const F = C.prototype;
  const raises = kind === "inherits" || kind === "compiled";
  const noError = noFailure(ctx,path);
  const extra = "anotherVariableNotReserveWord";
  const last = "anotherVariable";
  const checks = kind === "eval" ? [[1,1,"public"],[2,2,extra]]
    : kind === "assigned" ? [[1,1,"public"],[2,2,last]]
    : kind === "catch" ? [["undefined","undefined","typeof public"],["undefined","undefined","typeof "+extra]]
    : [];
  const same = sameChecks(ctx,path,checks);
  const events = [];
  const names = ["err","public",extra,last,"testcase","funObj"];
  for (const name of names) assert.equal(name in ctx,false,path);
  let built,inner,outer;
  const syntax = e => {
    assert.equal(Object.getPrototypeOf(e),Syntax.prototype,path);
    assert.equal(e.constructor,Syntax,path);
  };
  if (kind === "catch") {
    ctx.assert = new Proxy(ctx.assert,{
      apply(fn,self,args) {
        assert.deepEqual([...args],[true,"err instanceof SyntaxError"],path);
        syntax(ctx.err);
        events.push("caught");
        return Reflect.apply(fn,self,args);
      }
    });
  }
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(raises,true,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],Syntax,path);
      const callback = new Proxy(args[1],{
        apply(f,r,xs) {
          events.push("callback");
          assert.equal(xs.length,0,path);
          try { return Reflect.apply(f,r,xs); }
          catch (e) {
            syntax(e);
            events.push("error");
            outer = e;
            throw e;
          }
        }
      });
      return Reflect.apply(fn,self,[Syntax,callback]);
    }
  });
  if (body !== null) {
    ctx.Function = new Proxy(C,{
      construct(target,args,newTarget) {
        assert.equal(newTarget,ctx.Function,path);
        assert.deepEqual([...args],["a",body],path);
        const fn = Reflect.construct(target,args,target);
        assert.equal(Object.getPrototypeOf(fn),F,path);
        assert.equal(fn.length,1,path);
        assert.equal(fn.name,"anonymous",path);
        events.push("compiled");
        built = new Proxy(fn,{
          apply(f,self,xs) {
            events.push("called");
            assert.equal(xs.length,0,path);
            assert.equal("public" in ctx,false,path);
            try {
              const result = Reflect.apply(f,self,xs);
              assert.equal(result,undefined,path);
              events.push("returned");
              return result;
            } catch(e) {
              syntax(e);
              inner = e;
              events.push("abrupt");
              throw e;
            }
          },
        });
        return built;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    noError();
    same();
    assert.equal(ctx.eval,originalEval,path);
    assert.equal(spec.probes,checks.length + Number(raises || kind === "catch"),path);
    const order = [];
    if (raises) order.push("callback");
    if (body !== null) order.push("compiled","called",raises?"abrupt":"returned");
    if (raises) order.push("error");
    if (kind === "catch") order.push("caught");
    assert.deepEqual(events,order,path);
    if (kind === "compiled") assert.equal(inner,outer,path);
    const declared = new Map();
    if (kind === "catch") declared.set("err",ctx.err);
    if (kind === "assigned") declared.set("funObj",built);
    if (kind === "isolated") {
      assert.equal(Object.getPrototypeOf(ctx.testcase),F,path);
      assert.equal(ctx.testcase.name,"testcase",path);
      assert.equal(ctx.testcase.length,0,path);
      declared.set("testcase",ctx.testcase);
    }
    bindings(ctx,path,["err","funObj","testcase"],declared);
    const dynamic = new Map();
    if (!raises && kind !== "catch") dynamic.set("public",1);
    if (kind === "eval") dynamic.set(extra,2);
    if (kind === "assigned") dynamic.set(last,2);
    for (const key of ["public",extra,last]) {
      const d = Object.getOwnPropertyDescriptor(ctx,key);
      if (dynamic.has(key)) {
        assert.deepEqual(d,{value:dynamic.get(key),writable:true,enumerable:true,configurable:true},path);
      } else {
        assert.equal(d,undefined,path);
        assert.equal(key in ctx,false,path);
      }
    }
  };
}

export const directiveEval = makeObserver(cases,monitor);
