import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, sameChecks } from "./try-flow.mjs";
export { requireSmThrows } from "./sm-poison.mjs";

const cases = new Map([
  ["test/staging/sm/generators/yield-iterator-close.js",{"sha256":"b41a753589cd5dd506db695688aa64cde35b33fabb49856a439327d326f4f6dc","kind":"break","probes":2,"profile":"smBreak"}],
]);

export const smBreak=makeObserver(cases,(ctx,{path},mode,{probes})=>{
  const proto=new Script("Object.getPrototypeOf(function*(){}).prototype").runInContext(ctx,{timeout:1000});
  const saved=Object.getOwnPropertyDescriptor(proto,"return");
  let calls=0, failures=0;
  const done=sameChecks(ctx,path,[[1,1],[42,42,undefined]]);
  const monitored=new Proxy(saved.value,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      assert.ok(calls<probes,path);
      const first=calls++===0;
      assert.equal(Object.getPrototypeOf(self),first?ctx.wrapNoThrow.prototype:ctx.wrapThrow.prototype,path);
      assert.equal(ctx.returnCalled,first?0:1,path);
      try {
        const output=Reflect.apply(fn,self,args);
        assert.equal(first,true,path);
        assert.equal(output.done,true,path);
        assert.equal(output.value,undefined,path);
        return output;
      } catch(error) {
        assert.equal(first,false,path);
        assert.equal(error,42,path);
        failures++;
        throw error;
      }
    }
  });
  Object.defineProperty(proto,"return",{...saved,value:monitored});
  return output=>{
    try {
      done();
      assert.equal(output,undefined,path);
      assert.equal(ctx.returnCalled,1,path);
      assert.equal(calls,2,path);
      assert.equal(failures,1,path);
    } finally {
      Object.defineProperty(proto,"return",saved);
    }
  };
});
