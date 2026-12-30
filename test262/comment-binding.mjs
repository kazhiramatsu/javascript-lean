import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/comments/S7.4_A1_T1.js",{"sha256":"add7d9e3ab9a98f468de7f1d32ce8f28ac2cd4e3483e51c5132ba3eed6fb26b9","kind":"line","probes":3,"profile":"commentBinding"}],
  ["test/language/comments/S7.4_A2_T1.js",{"sha256":"8fe92496f6c00d15acdd27feae47dc205e84f982b0bf33ddd361a24e1d9e881d","kind":"multi","probes":6,"profile":"commentBinding"}],
]);


function monitor(ctx,row,mode,spec) {
  const { path } = row;
  const before = new Set(Reflect.ownKeys(ctx));
  for (const name of ["x","y","string"]) assert.equal(name in ctx,false,path);
  const full = spec.kind==="multi";
  const checkY = [undefined,undefined,"The value of `y` is expected to equal `undefined`"];
  const values = [
    [0,0,"The value of `x` is 0"], checkY, ...(full ? [checkY] : []),
    [true,true,"isNaN(y) returns true"]
  ];
  const texts = ["/*var y = 0*/","/*var y = 0"];
  if (full) for (const s of texts) values.push([s,s,'The value of `string` is "' + s + '"']);
  assert.equal(spec.probes,values.length,path);
  const compare = sameChecks(ctx,path,values);
  const noError = noFailure(ctx,path);
  let conversions = 0;
  ctx.isNaN = new Proxy(ctx.isNaN,{
    apply(target,self,args) {
      assert.equal(++conversions,1,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],NaN,path);
      assert.equal(ctx.y,NaN,path);
      if (full) assert.equal(ctx.string,undefined,path);
      const value = Reflect.apply(target,self,args);
      assert.equal(value,true,path);
      return value;
    }
  });
  return result => {
    compare();
    noError();
    assert.equal(conversions,1,path);
    assert.equal(result,undefined,path);
    const globals = new Map([["x",0],["y",NaN]]);
    if (full) globals.set("string",texts[1]);
    const additions = Reflect.ownKeys(ctx).filter(k=>!before.has(k));
    assert.deepEqual(additions.sort(),[...globals.keys()].sort(),path);
    bindings(ctx,path,["x","y","string"],globals);
  };
}
export const commentBinding = makeObserver(cases,monitor);
