// Run after a pristine execution. Only the two direct Function calls in
// the pinned script may request string compilation in this second realm.
import assert from "node:assert/strict";
import { Script } from "node:vm";

export function traceInstanceStorage(ctx,script,path) {
  const {RegExp:R,Function:F,TypeError:T,Math:M,assert:A} = ctx;
  const disabled = () => assert.fail("Unexpected dynamic constructor in " + path);
  ctx.eval = disabled;
  const protos = new Script(
    "[Function.prototype, Object.getPrototypeOf(function*(){}), " +
    "Object.getPrototypeOf(async function(){}), Object.getPrototypeOf(async function*(){})]"
  ).runInContext(ctx,{timeout:1000});
  for (const p of protos) Object.defineProperty(p,"constructor",{value:disabled});

  const functions = [], returned = [], observed = [], writes = [];
  let draws = 0, checks = 0, converted = 0, failed = 0;
  ctx.Function = new Proxy(F,{
    construct:disabled,
    apply(fn,self,args) {
      assert.equal(self,undefined,path);
      assert.deepEqual([...args],["return /(?:)/;"],path);
      assert.ok(functions.length<2,path);
      const index = functions.length;
      const factory = new Proxy(Reflect.apply(fn,self,args),{
        construct:disabled,
        apply(body,receiver,params) {
          assert.equal(params.length,0,path);
          if (index === 0) assert.equal(receiver,ctx.choices[1],path);
          else assert.equal(receiver,undefined,path);
          const result = Reflect.apply(body,receiver,params);
          assert.equal(Object.getPrototypeOf(result),R.prototype,path);
          assert.equal(result.source,"(?:)",path);
          assert.equal(result.lastIndex,0,path);
          returned.push(index);
          return result;
        }
      });
      functions.push(factory);
      return factory;
    }
  });
  A.sameValue = new Proxy(A.sameValue,{
    apply(fn,self,args) {
      const out = Reflect.apply(fn,self,args);
      checks++;
      return out;
    }
  });
  M.random = new Proxy(M.random,{
    apply(fn,self,args) {
      const out = Reflect.apply(fn,self,args);
      assert.ok(out>=0 && out<1,path);
      draws++;
      return out;
    }
  });
  R.prototype.exec = new Proxy(R.prototype.exec,{
    apply(fn,self,args) {
      assert.equal(args.length,1,path);
      const d = Object.getOwnPropertyDescriptor(self,"lastIndex");
      if (typeof d.value==="object") {
        assert.equal(d.value,ctx.obj,path);
        const method = d.value.valueOf;
        d.value.valueOf = new Proxy(method,{
          apply(valueOf,receiver,params) {
            assert.equal(receiver,d.value,path);
            assert.equal(params.length,0,path);
            const out = Reflect.apply(valueOf,receiver,params);
            assert.equal(out,2,path);
            converted++;
            return out;
          }
        });
      }
      try {
        const out = Reflect.apply(fn,self,args);
        observed.push(out?.index ?? null);
        writes.push(self.lastIndex);
        return out;
      } catch (e) {
        assert.ok(e instanceof T,path);
        assert.equal(d.writable,false,path);
        assert.equal(d.value,2,path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(self,"lastIndex"),d,path);
        failed++;
        throw e;
      }
    }
  });
  assert.equal(script.runInContext(ctx,{timeout:1500}),undefined,path);
  assert.equal(ctx.choices[1].get,functions[0],path);
  assert.deepEqual(returned,[1,0],path);
  assert.deepEqual(observed,[0,4,null,3,6,6],path);
  assert.deepEqual(writes,[4,8,0,6,7,7],path);
  assert.deepEqual([functions.length,converted,failed,draws,checks],[2,1,1,1,164],path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(ctx.r,"lastIndex"),
    {value:2,writable:false,configurable:false,enumerable:false},path);
}
