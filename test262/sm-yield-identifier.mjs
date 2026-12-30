import assert from "node:assert/strict";
import { bindings, makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/generators/yield-non-regexp.js",{"sha256":"301d7b71615da9d40b43943e73eae44cb19650d1f0e5efb864f1b58d4ff9fa40","kind":"division","probes":1,"profile":"smYieldIdentifier"}],
]);

export const smYieldIdentifier=makeObserver(cases,(ctx,{path},mode,spec)=>{
  assert.equal(mode,"sloppy",path);
  assert.equal(spec.probes,1,path);
  const data=new Map([
    ["BUGNUMBER",1099956],
    ["summary","The token next to yield should be tokenized as non-operand if yield is a valid name"],
    ["yield",12],["a",3],["b",6],["g",2],["yieldParsedAsIdentifier",true],
  ]);
  const checked=sameChecks(ctx,path,[[true,true]]);
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args){
      assert.equal(self,ctx.assert,path);
      bindings(ctx,path,data.keys(),data);
      return Reflect.apply(fn,self,args);
    }
  });
  return result=>{
    checked();
    bindings(ctx,path,data.keys(),data);
    assert.equal(result,undefined,path);
  };
});
