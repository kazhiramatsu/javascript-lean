import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/call/S11.2.4_A1.1_T1.js",{"sha256":"0e808f4e6dbae5f31bdb3eb8ed0eb15323d96df4556910850de431786165f254","profile":"callActual","kind":"empty","probes":2}],
  ["test/language/expressions/call/S11.2.4_A1.1_T2.js",{"sha256":"e8eb9e80234e199b772b12cc8707f8251d6bdc937d4ef88324e97c0cff3d812e","profile":"callActual","kind":"formals","probes":3}],
  ["test/language/expressions/call/S11.2.4_A1.2_T1.js",{"sha256":"68cc30cec9965b00f88a4a643f75b3a58bf30c2821c1a949b2a506bce9827400","profile":"callActual","kind":"extra","probes":5}],
  ["test/language/expressions/call/S11.2.4_A1.2_T2.js",{"sha256":"dae91ec8cd2ad06ecdde6ec7e515046df5c4c267e5efe9751552db8c3ed8f54c","profile":"callActual","kind":"mixed","probes":6}],
]);

const {verifyEval,requireSource,trace} = pinned(cases,
  new Map([["callActual",{flags:[],modes:["sloppy","strict"]}]]));
export {verifyEval};

const calls = [
  "f_arg()","f_arg(1)","f_arg(1,2)","f_arg(1,2,3)"
].map(text => new Script(text));

function install(ctx,path,arity) {
  const finish = noFailure(ctx,path);
  const proto = ctx.Function.prototype;
  return result => {
    assert.equal(result,undefined,path);
    finish();
    const f = ctx.f_arg;
    assert.equal(typeof f,"function",path);
    expectData(path,ctx,"f_arg",f,true,true,false);
    assert.equal(Object.getPrototypeOf(f),proto,path);
    expectData(path,f,"length",arity,false,false,true);
    expectData(path,f,"name","f_arg",false,false,true);
    for (const name of ["x","y","arguments"]) assert.equal(Object.hasOwn(ctx,name),false,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path} = row;
  const arity = ["mixed","formals"].includes(spec.kind) ? 2 : 0;
  const done = install(ctx,path,arity);
  return result => {
    done(result);
    // The second realm exposes return objects after a clean Script run.
    // Only the four fixed calls below can be used for this extra inspection.
    trace(row,mode,spec,source,t=>{
      const finish = install(t,path,arity);
      const root = t.Object.prototype;
      return answer => {
        finish(answer);
        const ns = spec.kind==="extra" ? [3,3,3,3,3] :
          spec.kind==="mixed" ? [3,1,2,3,3] : [0,0];
        const seen = new Set();
        for (const n of ns) {
          const a = calls[n].runInContext(t,{timeout:1000});
          assert.equal(Object.getPrototypeOf(a),root,path);
          assert.equal(seen.has(a),false,path);
          seen.add(a);
          expectData(path,a,"length",n,true,false,true);
          for (let i=0;i<n;i++) expectData(path,a,String(i),i+1,true,true,true);
          assert.equal(String(n) in a,false,path);
          if (mode==="strict") {
            const d = Object.getOwnPropertyDescriptor(a,"callee");
            assert.ok(d && !d.enumerable && !d.configurable,path);
            assert.equal(typeof d.get,"function",path);
            assert.equal(typeof d.set,"function",path);
          } else expectData(path,a,"callee",t.f_arg,true,false,true);
        }
        assert.equal(seen.size+(arity===2 ? 1 : 0),spec.probes,path);
      };
    });
  };
}
export const callActual = makeObserver(cases,monitor);
