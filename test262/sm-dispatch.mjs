import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { requireSmThrows } from "./sm-poison.mjs";
import { requireSmShell } from "./sm-shell.mjs";

const cases = new Map([
  ["test/staging/sm/generators/delegating-yield-2.js",{"sha256":"f602cf0e6da00e38f7449e2f0133e810b568f3612a5b469d858b29dbc8bc5af7","kind":"dispatch","probes":36,"profile":"smDispatch"}],
]);

export function requireSmDispatch(harness) {
  requireSmThrows(harness);
  requireSmShell(harness);
}

export const smDispatch=makeObserver(cases,(ctx,{path},mode,{probes})=>{
  const checks=[];
  function result(v,done=false) {
    checks.push([v,v],[done,done]);
  }
  const raised=()=>checks.push([42,42,undefined]);
  const twice=()=>checks.push([84,84]);
  result(1); raised(); raised();
  result(1); result(42); raised(); raised();
  result(1); twice(); result(undefined,true);
  result(13,true);
  result(1); const missing=checks.length; raised();
  result(1); twice(); twice(); twice(); result(undefined,true);
  result(1); twice(); twice(); result(42); result(undefined,true);
  assert.equal(checks.length+1,probes,path);
  const pairs=new Set(), children=new Set();
  let seen=0, failures=0;
  const type=ctx.TypeError;
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(seen<checks.length,path);
      const expected=checks[seen++];
      assert.deepEqual([...args],expected,path);
      pairs.add(ctx.outer);
      children.add(ctx.inner);
      assert.notEqual(ctx.inner,ctx.outer,path);
      if(seen>missing) assert.equal(failures,1,path);
      return Reflect.apply(fn,receiver,args);
    }
  });
  ctx.assert.throws=new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.equal(args.length,2,path);
      assert.equal(seen,missing,path);
      assert.equal(args[0],type,path);
      assert.equal(args[1],ctx.outer_throw_42,path);
      assert.equal(Object.hasOwn(ctx.GeneratorObjectPrototype,"throw"),false,path);
      const returned=Reflect.apply(fn,receiver,args);
      failures++;
      return returned;
    }
  });
  return output=>{
    assert.equal(output,undefined,path);
    assert.equal(seen,checks.length,path);
    assert.equal(failures,1,path);
    assert.equal(pairs.size,7,path);
    assert.equal(children.size,7,path);
    const d=Object.getOwnPropertyDescriptor(ctx.GeneratorObjectPrototype,"throw");
    assert.equal(d.value,ctx.GeneratorObjectPrototype_throw,path);
    assert.ok(d.enumerable&&d.writable&&d.configurable,path);
  };
});
