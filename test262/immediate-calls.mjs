import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings, counters, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/function/S10.1.1_A1_T2.js",{"sha256":"1929e47626a1704fbb6c6ed59b8efa1741802f389c1b3728c673b5e2a45205e4","kind":"calls","probes":3,"profile":"immediateCalls"}],
]);


const values = new Map([["x",1],["y",2],["z",3]]);
const order = [...values].flatMap(([k,n])=>[["set",k,n],["get",k,n]]);
function monitor(ctx,row,mode,spec,source) {
  const {path}=row;
  for (const k of [...values.keys(),"f1"]) assert.equal(k in ctx,false,path);
  const clean=noFailure(ctx,path);
  return result=>{
    clean();
    assert.equal(result,undefined,path);
    bindings(ctx,path,[...values.keys(),"f1"],values);
    assert.equal("f1" in ctx,false,path);
    instrument(row,mode,spec,source,other=>{
      const done=counters(other,path,values.keys(),order);
      return out=>{
        assert.equal(out,undefined,path);
        assert.equal("f1" in other,false,path);
        done();
      };
    });
  };
}
export const immediateCalls=makeObserver(cases,monitor);
