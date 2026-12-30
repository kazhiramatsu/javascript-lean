import assert from "node:assert/strict";
import { strictGate, observeCompilations } from "./sm-strict-syntax.mjs";

const cases = new Map([
  ["test/staging/sm/strict/11.1.5.js",{"sha256":"2610f401f89c2fcce1ec8293d45030ea2f3c191df7fd5c76d8b1ab22aab74c0b","kind":"properties","probes":31,"profile":"smStrictProperties","dynamic":true}],
]);

const gate = strictGate(cases, "smStrictProperties");
export const { permitsEval, verifyEval } = gate;

// Observe every constructor input against its argument at the assertion
// boundary. No user function or generated getter is called by the monitor.
export const smStrictProperties = gate.observer((ctx,{path},spec)=>{
  const verify = observeCompilations(ctx,path);
  const predicate = ctx.parsesSuccessfully;
  const original = ctx.testLenientAndStrict;
  const rows = [];
  ctx.testLenientAndStrict = new Proxy(original,{
    apply(fn,self,args) {
      const row = {args:[...args]};
      rows.push(row);
      row.result = Reflect.apply(fn,self,args);
      return row.result;
    }
  });
  return result=>{
    ctx.testLenientAndStrict = original;
    assert.equal(result,undefined,path);
    assert.equal(rows.length,spec.probes,path);
    const expected = [];
    for (const {args,result} of rows) {
      assert.equal(args.length,3,path);
      const [code,loose,tight] = args;
      assert.equal(typeof code,"string",path);
      assert.ok(code.startsWith("({") && code.endsWith("})"),path);
      assert.equal(loose,predicate,path);
      assert.equal(tight,predicate,path);
      assert.equal(result,true,path);
      expected.push(["'use strict'; "+code,false],[code,false]);
    }
    assert.equal(expected.length,62,path);
    verify(expected);
  };
});
