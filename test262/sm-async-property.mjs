import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/async-functions/property.js",{"sha256":"a56fee77686de5652e83aa596d8a029641d51080478c98c45b794c04a7c78f9d","kind":"local","probes":11,"profile":"smAsyncProperty"}],
]);

export const smAsyncProperty=makeObserver(cases,(ctx,row,mode,spec)=>{
  const {path}=row;
  const names=["a","async","other"];
  for(const name of names) assert.equal(name in ctx,false,path);
  const expected=[10,true,"async",11,12,13,14,15,16,15,16];
  assert.equal(expected.length,spec.probes,path);
  const check=sameChecks(ctx,path,expected.map(v=>[v,v]));
  const proto=ctx.Function.prototype;
  return result=>{
    check();
    assert.equal(result,undefined,path);
    assert.equal(ctx.Function.prototype,proto,path);
    for(const name of names) assert.equal(name in ctx,false,path);
  };
});
