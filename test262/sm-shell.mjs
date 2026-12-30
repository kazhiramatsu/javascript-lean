import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

const cases = new Map([
  ["test/staging/sm/generators/delegating-yield-12.js",{"sha256":"2a0a8d208f1655b6b837f5b1f52da6c1d9902874655ea3ba3e459bcf218d63ce","kind":"wrapper","probes":18,"profile":"smShell"}],
  ["test/staging/sm/generators/delegating-yield-3.js",{"sha256":"a82bac2fb1da767a0c37dc94c7a467ab96e5896d817ca13b3b4ca718e9bb994a","kind":"patch","probes":18,"profile":"smShell"}],
  ["test/staging/sm/generators/delegating-yield-4.js",{"sha256":"75141b9cbdb6dfcbf03a0b044147e2d04e5b353cec7b6a9939042b7ac6e83c1b","kind":"shared","probes":12,"profile":"smShell"}],
]);

export function requireSmShell(harness) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("sm/non262-generators-shell.js")),
    "a489ee0e718066080dae7766f4884e1f69ede4e6391b1372f022818e6c90bad6");
}

export const smShell=makeObserver(cases,(ctx,{path},mode,{kind,probes})=>{
  const seen=[];
  const ordinary=ctx.Object.prototype;
  const checks=[];
  const calls=[];
  function step(name,value,done=false) {
    calls.push([name,value,done]);
    checks.push([value,value],[done,done]);
  }
  switch(kind) {
    case "patch":
      for(const own of [true,false]) {
        step("outer",0);
        step("outer",1);
        checks.push([true,true],[true,true]);
        step("outer",2);
        if(own) step("outer",42,true);
      }
      break;
    case "shared":
      ["outer1","outer2","inner","outer1","outer2","inner"].forEach((name,i)=>step(name,i));
      break;
    case "wrapper":
      for(let k=0;k<2;k++) {
        for(const value of [1,2,3]) step("iter",value);
        step("iter",undefined,true);
        checks.push(["innnn","innnn"]);
      }
      break;
    default: assert.fail(path);
  }
  assert.equal(checks.length,probes,path);
  const complete=sameChecks(ctx,path,checks);
  let results=0;
  ctx.assertIteratorResult=new Proxy(ctx.assertIteratorResult,{
    apply(fn,receiver,args) {
      assert.equal(args.length,3,path);
      const [cell,value,done]=args;
      assert.equal(Object.getPrototypeOf(cell),ordinary,path);
      assert.deepEqual(Reflect.ownKeys(cell),["value","done"],path);
      assert.equal(cell.value,value,path);
      assert.equal(cell.done,done,path);
      results++;
      return Reflect.apply(fn,receiver,args);
    }
  });
  for(const [name,done] of [["assertIteratorNext",false],["assertIteratorDone",true]]) {
    ctx[name]=new Proxy(ctx[name],{
      apply(fn,receiver,args) {
        assert.equal(args.length,2,path);
        assert.ok(seen.length<calls.length,path);
        const [variable,v,exhausted]=calls[seen.length];
        assert.equal(args[0],ctx[variable],path);
        assert.equal(args[1],v,path);
        assert.equal(exhausted,done,path);
        seen.push(args[0]);
        return Reflect.apply(fn,receiver,args);
      }
    });
  }
  return result=>{
    complete();
    assert.equal(result,undefined,path);
    assert.equal(results,calls.length,path);
    assert.equal(seen.length,calls.length,path);
    assert.equal(new Set(seen).size,kind==="shared"?3:2,path);
    if(kind==="wrapper") assert.equal(ctx.log,"innnn",path);
    if(kind==="patch") {
      assert.notEqual(ctx.GeneratorObjectPrototype.next,ctx.GeneratorObjectPrototype_next,path);
      assert.equal(ctx.innerNextFn,ctx.GeneratorObjectPrototype_next,path);
      assert.equal(Object.hasOwn(ctx.inner,"next"),false,path);
    }
  };
});
