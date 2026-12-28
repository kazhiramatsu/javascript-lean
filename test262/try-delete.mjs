import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/S12.14_A4.js",{"sha256":"863ebbc2fdd3e08897285847e4b74e9ac96aa92dd426830a1633ce2b8b826f34","kind":"catch"}],
]);


export const observer=makeObserver(cases,(ctx,row,mode)=>{
  const { path }=row,names=["e","err"];
  assert.equal(mode,"sloppy",path);
  for(const name of names) assert.equal(name in ctx,false,path);
  // The last empty handler would also catch the sentinel Test262Error.
  // Count construction itself, not just escaping errors.
  const passed=noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    passed();
    bindings(ctx,path,names,new Map());
    const Ref=new Script("ReferenceError").runInContext(ctx,{timeout:1000});
    for(const code of names) {
      assert.throws(()=>new Script(code).runInContext(ctx,{timeout:1000}),
        e=>e?.constructor===Ref,path);
    }
    passed();
  };
});
