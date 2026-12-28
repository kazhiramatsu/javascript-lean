import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/variable/S12.2_A1.js",{"sha256":"d7ba1d48364b84abda4867c70701ef045268a632da8bd043c169e100a207dd24","kind":"ordered","probes":1}],
  ["test/language/statements/variable/S12.2_A3.js",{"sha256":"a3bfb7b5c5f5b4abbe70a647578bb39fa2c7a6a1898e1f75e724944f146a4463","kind":"frames","probes":0}],
  ["test/language/statements/variable/S14_A1.js",{"sha256":"aca8c983ffe46c17ce7bb16cf215eda4eed23ac7ba03fd8538558a6d3e880163","kind":"closure","probes":0}],
]);


const missing = "__something__undefined";
const eager = ["__x","__y","__z"];
const names = [...eager,missing,"__var","THERE","HERE","__func","e"];

// The main realm always has unmodified ordinary global data properties.
// Count accesses only after authenticating the bytes again in another realm.
function trace(row,mode,spec,source) {
  const {path} = row;
  instrument(row,mode,spec,source,other => {
    const ordered = spec.kind === "ordered";
    if (ordered) {
      new Script(
        "assert.throws = function(C,cb) {" +
        "  try { cb(); } catch (e) { if (e.constructor === C) return; throw e; }" +
        "  throw new Test262Error();" +
        "};"
      ).runInContext(other,{timeout:1000});
    }
    const events = ordered ? [
      ["get","__x",undefined],["set","__x",undefined],
      ["get","__x",undefined],["set","__y","liar"],
      ["get","__z",undefined],["get","__x",undefined],["set","__z",1],
      ["get","__y","liar"],["get","__z",1],
      ["set","__y",true],["get","__y",true],["set","__z","smeagol"],
      ["get","__y",true],["set","__z","smeagol"],
    ] : [
      ["set","__var","OUT"],["get","__var","OUT"],
      ["set","__var","IN"],["set","__var","INNERED"],
      ["get","__var","INNERED"],["get","__var","INNERED"],
    ];
    const complete = counters(other,path,ordered ? eager : ["__var"],events);
    return value => {
      assert.equal(value,undefined,path);
      assert.equal(missing in other,false,path);
      complete();
    };
  });
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const err = ctx.ReferenceError, proto = err.prototype;
  const functionProto = ctx.Function.prototype;
  const clean = noFailure(ctx,path);
  bindings(ctx,path,names,new Map());
  assert.equal(missing in ctx,false,path);
  let claims = 0, calls = 0, caught = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(++claims,spec.probes,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],err,path);
      bindings(ctx,path,names,new Map([["__x",undefined],["__y","liar"],["__z",1]]));
      const callback = new Proxy(args[1],{
        apply(cb,receiver,params) {
          assert.equal(++calls,1,path);
          assert.equal(params.length,0,path);
          try {
            return Reflect.apply(cb,receiver,params);
          } catch (e) {
            assert.equal(++caught,1,path);
            assert.equal(e.constructor,err,path);
            assert.equal(Object.getPrototypeOf(e),proto,path);
            assert.equal(missing in ctx,false,path);
            throw e;
          }
        }
      });
      const result = Reflect.apply(fn,self,[err,callback]);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(claims,spec.probes,path);
    assert.equal(calls,claims,path);
    assert.equal(caught,calls,path);
    assert.equal(missing in ctx,false,path);
    if (spec.kind === "closure") {
      const f = ctx.__func;
      bindings(ctx,path,names,new Map([["THERE","I'm there"],["HERE","I'm here"],["__func",f]]));
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),functionProto,path);
      for (const [name,value] of [["name","__func"],["length",0]]) {
        const d = Object.getOwnPropertyDescriptor(f,name);
        assert.equal(d.value,value,path);
        assert.equal(d.writable,false,path);
        assert.equal(d.enumerable,false,path);
        assert.equal(d.configurable,true,path);
      }
      return;
    }
    const final = spec.kind === "ordered"
      ? [["__x",undefined],["__y",true],["__z","smeagol"]]
      : [["__var","INNERED"]];
    bindings(ctx,path,names,new Map(final));
    trace(row,mode,spec,source);
  };
});
