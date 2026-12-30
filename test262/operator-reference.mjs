import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/logical-not/symbol-logical-not-evaluation.js",{"sha256":"66478b111d49577ac113a40ccfc4e333213e25daed804cb68588ddb156097ecd","kind":"symbol","probes":3,"profile":"operatorReference"}],
  ["test/language/expressions/member-expression/computed-reference-null-or-undefined.js",{"sha256":"816dbd1ea74547f1466a70de2b611aa27a1e06f41179144e4d7c2ea722772645","kind":"nullish","probes":2,"profile":"operatorReference"}],
]);

function watchSymbol(ctx,path) {
  assert.ok(!Object.hasOwn(ctx,"sym"),path);
  const symbol = new Script("Symbol").runInContext(ctx,{timeout:1000});
  const outgoing = [
    [false,false,"`!sym` is `false`"],
    [true,true,"`!!sym` is `true`"],
    [true,"`sym` evaluates to `true`"],
  ];
  let count = 0;
  function check(bare) {
    return {apply(fn,receiver,args) {
      assert.ok(count < outgoing.length,path);
      assert.equal(bare,count===2,path);
      const expected = outgoing[count++];
      assert.equal(args.length,expected.length,path);
      expected.forEach((x,i) => assert.equal(args[i],x,path));
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      return result;
    }};
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,check(false));
  ctx.assert = new Proxy(ctx.assert,check(true));
  return () => {
    assert.equal(count,3,path);
    const v = ctx.sym;
    assert.equal(typeof v,"symbol",path);
    assert.equal(v.description,undefined,path);
    assert.equal(symbol.keyFor(v),undefined,path);
    assert.notEqual(v,symbol(),path);
    expectData(path,ctx,"sym",v,true,true,false);
  };
}

function watchReads(ctx,path) {
  const type = new Script("TypeError").runInContext(ctx,{timeout:1000});
  let attempted = 0;
  const caught = [];
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],type,path);
      assert.equal(typeof args[1],"function",path);
      const index = attempted++;
      assert.equal(caught.length,index,path);
      const callback = new Proxy(args[1],{
        apply(test,self,params) {
          assert.equal(params.length,0,path);
          assert.equal(caught.length,index,path);
          try { return Reflect.apply(test,self,params); }
          catch (error) {
            assert.equal(Object.getPrototypeOf(error),type.prototype,path);
            assert.ok(!caught.includes(error),path);
            caught.push(error);
            throw error;
          }
        }
      });
      const result = Reflect.apply(fn,receiver,[type,callback]);
      assert.equal(caught.length,index+1,path);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return () => {
    assert.equal(attempted,2,path);
    assert.equal(caught.length,2,path);
    for (const key of ["base","prop"]) assert.ok(!Object.hasOwn(ctx,key),path);
  };
}

export const operatorReference = makeObserver(cases,(ctx,row,_mode,spec) => {
  const { path } = row;
  const noPoison = noFailure(ctx,path);
  const finish = spec.kind==="symbol" ? watchSymbol(ctx,path) : watchReads(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    finish();
    noPoison();
  };
});
