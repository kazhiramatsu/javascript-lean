import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/block/S12.1_A2.js",{"sha256":"76ba101d165a701d6553af2f36d967f99bd0d48b56c85374b210a246dbb77697","kind":"reference","probes":1}],
  ["test/language/statements/block/S12.1_A5.js",{"sha256":"755f9b03164eeee2be8c5b0c72610bf1a9acfec9b8dced6dd239577cfd3960e7","kind":"nested","probes":0}],
]);

function intrinsic(error,ref,path) {
  assert.equal(typeof error,"object",path);
  assert.ok(error !== null,path);
  assert.equal(Object.getPrototypeOf(error),ref.prototype,path);
  assert.equal(error.constructor,ref,path);
}

export const observer = makeObserver(cases,(ctx,row,_mode,spec) => {
  const {path} = row;
  const clean = noFailure(ctx,path);
  const ref = ctx.ReferenceError;
  const expected = spec.probes;
  assert.equal('x' in ctx,false,path);
  let assertions = 0, calls = 0, abrupt = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.ok(++assertions <= expected,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ref,path);
      assert.equal(typeof args[1],"function",path);
      const callback = new Proxy(args[1],{
        apply(body,self,parameters) {
          assert.ok(++calls <= expected,path);
          assert.equal(parameters.length,0,path);
          try {
            return Reflect.apply(body,self,parameters);
          } catch (e) {
            intrinsic(e,ref,path);
            ++abrupt;
            throw e;
          }
        }
      });
      const result = Reflect.apply(fn,receiver,[ref,callback]);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    clean();
    assert.equal(assertions,expected,path);
    assert.equal(calls,expected,path);
    assert.equal(abrupt,expected,path);
    bindings(ctx,path,["x","e"],new Map());
  };
});
