import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/const/syntax/const-invalid-assignment-next-expression-for.js",{"sha256":"f062f2ae1ab547d3cf6b719eab80b9e01967ad80326bdbfd6bd5964f797e500e","kind":"increment","probes":1}],
  ["test/language/statements/const/syntax/const-invalid-assignment-statement-body-for-in.js",{"sha256":"14f7a549f1ff96e73be9200b4b853eccd9907779d8f9c12285630a6f9f19cb84","kind":"key","probes":1}],
  ["test/language/statements/const/syntax/const-invalid-assignment-statement-body-for-of.js",{"sha256":"5e1fc0de0d18bbdf65a4bd8431e6a46380ced89ed56fe09e8837e0d2c7b97ec4","kind":"value","probes":1}],
]);

function intrinsic(error,ref,path) {
  assert.equal(typeof error,"object",path);
  assert.ok(error !== null,path);
  assert.equal(Object.getPrototypeOf(error),ref.prototype,path);
  assert.equal(error.constructor,ref,path);
}

// The primary Script sees an unmodified intrinsic array iterator.
// This second context records next() and the missing return lookup.
function inspectLoop(row,mode,spec,source) {
  const {path} = row;
  instrument(row,mode,spec,source,ctx => {
    const inspect = code => new Script(code).runInContext(ctx,{timeout:1000});
    const type = inspect("TypeError");
    const proto = inspect("Object.getPrototypeOf([][Symbol.iterator]())");
    assert.equal("return" in proto,false,path);
    const helper = inspect("assert");
    const calls = [];
    let iterator;
    proto.next = new Proxy(proto.next,{
      apply(fn,receiver,args) {
        assert.equal(args.length,0,path);
        const out = Reflect.apply(fn,receiver,args);
        assert.equal(out.done,false,path);
        assert.equal(out.value,1,path);
        iterator = receiver;
        calls.push("next");
        return out;
      }
    });
    Object.defineProperty(proto,"return",{
      configurable:true,
      get() {
        assert.equal(this,iterator,path);
        calls.push("get return");
        return undefined;
      }
    });
    helper.throws = (expected,f) => {
      assert.equal(expected,type,path);
      assert.equal(typeof f,"function",path);
      calls.push("enter");
      assert.throws(f,error => {
        intrinsic(error,type,path);
        calls.push("type error");
        return true;
      },path);
    };
    return value => {
      assert.equal(value,undefined,path);
      const expected = spec.kind === "value"
        ? ["enter","next","get return","type error"]
        : ["enter","type error"];
      assert.deepEqual(calls,expected,path);
    };
  });
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const clean = noFailure(ctx,path);
  const ref = ctx.TypeError;
  let assertions = 0, calls = 0, abrupt = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.equal(++assertions,1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ref,path);
      assert.equal(typeof args[1],"function",path);
      const callback = new Proxy(args[1],{
        apply(body,self,parameters) {
          assert.equal(++calls,1,path);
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
    assert.equal(assertions,1,path);
    assert.equal(calls,1,path);
    assert.equal(abrupt,1,path);
    bindings(ctx,path,["i","x"],new Map());
    inspectLoop(row,mode,spec,source);
  };
});
