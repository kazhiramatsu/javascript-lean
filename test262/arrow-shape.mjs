import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

import { orderedThrows } from "./eval-syntax.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/arrow-function/ArrowFunction_restricted-properties.js",{"sha256":"eb73a6df89af546bd73970fb9836a9a7965d01fe5245c97d5ccfd881d94b8559","kind":"restricted","probes":6}],
  ["test/language/expressions/arrow-function/arrow/concisebody-lookahead-assignmentexpression-1.js",{"sha256":"0e7bfd435fb24be1ad59606b533be66313064ee150eb83aa09a49786cf060e46","kind":"nestedArrow","probes":0}],
  ["test/language/expressions/arrow-function/arrow/concisebody-lookahead-assignmentexpression-2.js",{"sha256":"1f6f778ba262b2f78581343adf81e50cfce54311bd31085597ec5c8741830724","kind":"nestedFunction","probes":0}],
  ["test/language/expressions/arrow-function/extensibility.js",{"sha256":"d8612227ab490571afb46e599733ca7338026df961be41634aa2c639edf94bf0","kind":"extensible","probes":1}],
  ["test/language/expressions/arrow-function/prototype-rules.js",{"sha256":"1afeabbc4bc88183b3c069e91c0595b660ecf8ee824043ba0e241043b4d61dd9","kind":"prototype","probes":3}],
  ["test/language/expressions/arrow-function/throw-new.js",{"sha256":"b121f0578d84d0f52ab512f59988c9292c797fb1f7e4eaf520f145562fcb472e","kind":"construct","probes":1}],
]);


function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const {kind,probes} = spec;
  assert.equal(row.includes.length,0,path);
  const proto = ctx.Function.prototype;
  const restricted = ["caller","arguments"];
  const shape = (fn,name,length) => {
    assert.equal(typeof fn,"function",path);
    assert.equal(Object.getPrototypeOf(fn),proto,path);
    assert.equal(Object.isExtensible(fn),true,path);
    for (const key of ["prototype",...restricted]) assert.equal(Object.hasOwn(fn,key),false,path);
    expectData(path,fn,"name",name,false,false,true);
    expectData(path,fn,"length",length,false,false,true);
  };
  const descriptors = restricted.map(key => Object.getOwnPropertyDescriptor(proto,key));
  const message = key => 'Functions created using ArrowFunction syntactic form do not have own property "' + key + '"';
  const checks = kind === "restricted" ? restricted.map(k => [false,false,message(k)]) :
    kind === "prototype" ? [["function","function"],[proto,proto],[false,false]] : [];
  const expectedErrors = kind === "restricted" ? 4 : kind === "construct" ? 1 : 0;
  const clean = noFailure(ctx,path);
  const compared = sameChecks(ctx,path,checks);
  const errors = new Set();
  const caught = orderedThrows(ctx,path,ctx.TypeError,error => {
    assert.ok(!errors.has(error),path);
    errors.add(error);
  });
  let assertions = 0;
  if (kind === "extensible") {
    ctx.assert = new Proxy(ctx.assert,{apply(fn,receiver,args) {
      assert.equal(args.length,1,path);
      assert.equal(args[0],true,path);
      const out = Reflect.apply(fn,receiver,args);
      assert.equal(out,undefined,path);
      assertions++;
      return out;
    }});
  }
  return result => {
    clean();
    compared();
    caught(expectedErrors);
    assert.equal(assertions,kind === "extensible" ? 1 : 0,path);
    assert.equal(checks.length + errors.size + assertions,probes,path);
    if (kind === "nestedArrow" || kind === "nestedFunction") shape(result,"",1);
    else assert.equal(result,undefined,path);
    const named = kind === "restricted";
    bindings(ctx,path,["arrowFn"],new Map(named ? [["arrowFn",ctx.arrowFn]] : []));
    if (named) {
      shape(ctx.arrowFn,"arrowFn",0);
      restricted.forEach((key,i) => {
        const saved = descriptors[i];
        const current = Object.getOwnPropertyDescriptor(proto,key);
        assert.equal(current.enumerable,false,path);
        assert.equal(current.configurable,true,path);
        for (const slot of ["get","set"]) {
          assert.equal(typeof current[slot],"function",path);
          assert.equal(current[slot],saved[slot],path);
        }
      });
    }
  };
}

export const arrowShape = makeObserver(cases,monitor);
