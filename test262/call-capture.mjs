import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, sameChecks } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/call/scope-lex-close.js",{"sha256":"63c8b615fff429734f02835b1828606a7944cf91f58ec9588b7a8bd267643b6e","profile":"callCapture","kind":"letClose","probes":2}],
  ["test/language/expressions/call/scope-lex-open.js",{"sha256":"91313a050d7d0a9bcd1c17f4f03828b3b079de2d45001d3b91d7ad286061fad6","profile":"callCapture","kind":"letOpen","probes":2}],
  ["test/language/expressions/call/scope-var-close.js",{"sha256":"ff46c072e1dcf55fcae269c47c3faeec36a4c2fa42f941cd77b44060d7868b5c","profile":"callCapture","kind":"varClose","probes":2}],
  ["test/language/expressions/call/scope-var-open.js",{"sha256":"20baa13b2cfb6ae67d172111ce7f41da91ccf2e223dd76a70722ea96426c5740","profile":"callCapture","kind":"varOpen","probes":2}],
]);

const profiles = new Map([["callCapture",{flags:[],modes:["sloppy","strict"]}]]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);
const replay = {
  letOpen:new Script("n='changed'; [probeBefore(),probeInside()]"),
  varOpen:new Script("n='changed'; [probeBefore(),probeBody()]"),
  closed:new Script("x='changed'; [probe(),x]")
};

function install(ctx,path,kind) {
  const opened = kind.endsWith("Open");
  const inside = kind==="varOpen" ? undefined : "inside";
  const values = opened ? ["outside",inside] : [inside,"outside"];
  const same = sameChecks(ctx,path,values.map(x=>[x,x]));
  const finish = noFailure(ctx,path);
  const proto = ctx.Function.prototype;
  const name = opened ? "n" : "x";
  const dst = opened ? (kind==="varOpen" ? "probeBody" : "probeInside") : "probe";
  const labels = opened ? ["probeBefore","func",dst] : [dst];
  return result => {
    same();
    finish();
    assert.equal(result,undefined,path);
    expectData(path,ctx,name,"outside",true,true,false);
    const called = new Set();
    for (const id of labels) {
      const f = ctx[id];
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),proto,path);
      expectData(path,ctx,id,f,true,true,false);
      expectData(path,f,"name",id==="func" ? "n" : id,false,false,true);
      expectData(path,f,"length",0,false,false,true);
      called.add(f);
    }
    assert.equal(called.size,labels.length,path);
    return [opened,inside];
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const {kind} = spec;
  const check = install(ctx,path,kind);
  return result => {
    check(result);
    // Run a separate, authenticated realm before probing the globals.
    // Only the three fixed expressions above can be used after the Script.
    trace(row,mode,spec,source,t=>{
      const done = install(t,path,kind);
      return answer => {
        const [opened,inside] = done(answer);
        const values = replay[opened ? kind : "closed"].runInContext(t,{timeout:1000});
        assert.equal(values.length,2,path);
        assert.equal(values[0],opened ? "changed" : inside,path);
        assert.equal(values[1],opened ? inside : "changed",path);
      };
    });
  };
}

export const callCapture = makeObserver(cases,monitor);
