import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

const cases = new Map([
  ["test/staging/sm/generators/delegating-yield-10.js",{"sha256":"b72bd2241aa34902a9f7874b4ac9b230d719ada23e3c172642b1338b886bec59","kind":"poison","probes":6,"profile":"smPoison"}],
]);

export function requireSmThrows(harness) {
  requireAssertionHelpers(harness);
  assert.equal(sha256(harness.get("sm/assertThrowsValue.js")),
    "101f426e0b86f2b833248b509f09c55894865ea8aee41dc53748768ddab31b1a");
}

export const smPoison=makeObserver(cases,(ctx,{path},mode,{probes})=>{
  const inner=new Set(), outer=new Set();
  let calls=0, seen=0, token;
  const error=ctx.Error.prototype;
  ctx.assertThrowsValue=new Proxy(ctx.assertThrowsValue,{
    apply(fn,receiver,args) {
      assert.equal(args.length,2,path);
      assert.equal(typeof args[0],"function",path);
      assert.equal(args[1],ctx.Poison,path);
      assert.equal(Object.getPrototypeOf(args[1]),error,path);
      if(!calls) token=args[1];
      assert.equal(args[1],token,path);
      assert.equal(ctx.log,"",path);
      assert.equal(seen,calls*2,path);
      inner.add(ctx.inner);
      outer.add(ctx.outer);
      const next=Object.getOwnPropertyDescriptor(ctx.inner,"next");
      if(calls===0) {
        assert.equal(typeof next.get,"function",path);
        assert.equal(next.set,undefined,path);
        assert.equal(next.configurable,false,path);
      } else {
        assert.equal(typeof next.value,"function",path);
        assert.equal(next.writable,true,path);
      }
      assert.equal(typeof Object.getOwnPropertyDescriptor(ctx.inner,"throw").value,"function",path);
      calls++;
      const result=Reflect.apply(fn,receiver,args);
      assert.equal(seen,2*calls-1,path);
      return result;
    }
  });
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const thrown=seen%2===0;
      assert.equal(args.length,thrown?3:2,path);
      if(thrown) assert.equal(args[2],undefined,path);
      assert.equal(args[0],thrown?token:"",path);
      assert.equal(args[1],args[0],path);
      seen++;
      return Reflect.apply(fn,receiver,args);
    }
  });
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(seen,probes,path);
    assert.equal(calls,3,path);
    assert.equal(inner.size,3,path);
    assert.equal(outer.size,3,path);
    assert.equal(ctx.log,"",path);
    assert.equal(ctx.Poison,token,path);
  };
});
