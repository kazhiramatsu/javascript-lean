import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/12.14-10.js",{"sha256":"d63b9ef18a0b241bebaceecd8d6c376c568db549c33d26283578e8f1af416149","kind":"parameter"}],
  ["test/language/statements/try/12.14-11.js",{"sha256":"67f0eb58524295bc3cbe5b52e060354abfd82125d08353b4f4782418f0183496","kind":"inner"}],
  ["test/language/statements/try/12.14-12.js",{"sha256":"2f25283162f2ef5ac152a99b5674173578c61f1204497816e73b66b072400e5b","kind":"property"}],
  ["test/language/statements/try/12.14-9.js",{"sha256":"5e0f6a3d7e84ebc6b55f62f7cf77817dca6e293ec521afe612ca3e17f9439724","kind":"outer"}],
]);


export const observer = makeObserver(cases,(ctx,row,mode,spec) => {
  const { path } = row;
  const names = ["f","innerf","x","o","e"];
  for (const key of names) assert.equal(key in ctx,false,path);
  const checked = sameChecks(ctx,path,[[42,42]]);
  const passed = noFailure(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    checked();
    passed();
    const f = ctx.f;
    assert.equal(typeof f,"function",path);
    assert.equal(f.name,"f",path);
    assert.equal(f.length,1,path);
    bindings(ctx,path,names,new Map([["f",f]]));
    // Supplemental observations after Script completion, using fresh own data.
    for (const value of [-7,undefined]) {
      const o = Object.freeze({x:value});
      assert.equal(Reflect.apply(f,undefined,[o]),spec.kind==="property" ? value : 42,path);
      assert.equal(o.x,value,path);
    }
    checked();
    passed();
    bindings(ctx,path,names,new Map([["f",f]]));
  };
});
