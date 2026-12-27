import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-of/body-dstr-assign-error.js",{"sha256":"93dc9f05b616c66928072f65bc525694772216ba658b60234aac17b3fa51575f","kind":"body-dstr-assign-error","probes":3}],
  ["test/language/statements/for-of/body-put-error.js",{"sha256":"27e6379c51a4582142f3c5e14bf53fbbffeb16e25f1415c02109cc5f3372b2f7","kind":"body-put-error","probes":3}],
  ["test/language/statements/for-of/head-lhs-async-dot.js",{"sha256":"eefef01429ec5f07ff30a9c20d5017e61cd83d477bd56a7a0dfa048274772b91","kind":"head-lhs-async-dot","probes":1}],
  ["test/language/statements/for-of/head-lhs-async-escaped.js",{"sha256":"5c92345095440db013ab21d65be3bea9b6e2335a6e29f63b772936b4ed7aff41","kind":"head-lhs-async-escaped","probes":1}],
  ["test/language/statements/for-of/head-lhs-async-parens.js",{"sha256":"18d37271fe1061c927056576602f816d93114d91c9595e3b0dac7c990cff8602","kind":"head-lhs-async-parens","probes":1}],
  ["test/language/statements/for-of/head-lhs-cover.js",{"sha256":"07aed93e187bc6b7d2f21ff4b06518a4b40e49bdaf3e73fabc64ad7f4f68aea0","kind":"head-lhs-cover","probes":2}],
  ["test/language/statements/for-of/head-lhs-member.js",{"sha256":"acdbe61d3044bf413b806834279bc674e73d6a030694726fc5c7bfca1fbeb046","kind":"head-lhs-member","probes":2}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForOfAssign,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function monitorForOfAssign(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const { kind,probes } = spec;
  const fails = kind.startsWith("body-");
  const testError = inspect(ctx,"Test262Error");
  let count = 0;
  let setter;
  function verify() {
    if (fails) {
      const desc = Object.getOwnPropertyDescriptor(ctx.x,"attr");
      if (!setter) setter = desc.set;
      assert.equal(typeof setter,"function",path);
      assert.deepEqual(desc,{ get:undefined,set:setter,enumerable:true,configurable:true },path);
      assert.equal(ctx.iterationCount,0,path);
      assert.equal(ctx.callCount,1,path);
    } else if (kind === "head-lhs-async-dot") {
      assert.equal(ctx.async.x,1,path);
    } else if (kind.startsWith("head-lhs-async-")) {
      assert.equal(inspect(ctx,"async"),7,path);
      assert.ok(!Object.hasOwn(ctx,"async"),path);
    } else if (kind === "head-lhs-cover") {
      assert.equal(ctx.x,23,path);
    } else {
      assert.deepEqual(Object.getOwnPropertyDescriptor(ctx.x,"y"),
        { value:23,writable:true,enumerable:true,configurable:true },path);
    }
  }
  for (const name of ["throws","sameValue"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{
      apply(fn,receiver,args) {
        if (fails && count === 0) {
          assert.equal(ctx.iterationCount,0,path);
          assert.equal(ctx.callCount,0,path);
        }
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        assert.ok(count < probes,path);
        if (fails && count === 0) {
          assert.equal(name,"throws",path);
          assert.equal(args.length,2,path);
          assert.equal(args[0],testError,path);
          assert.equal(typeof args[1],"function",path);
        } else {
          assert.equal(name,"sameValue",path);
          let expected;
          if (fails) {
            expected = count === 1 ? [0,0,"The loop body is not evaluated"] :
              [1,1,"Iterator is closed"];
          } else {
            const x = probes === 2 ? count === 0 ? 23 : 1 :
              kind === "head-lhs-async-dot" ? 1 : 7;
            expected = [x,x];
            if (probes === 2) assert.equal(ctx.iterCount,count,path);
          }
          assert.deepEqual(Array.from(args),expected,path);
        }
        verify();
        count++;
        return result;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,probes,path);
    verify();
    if (probes === 2) assert.equal(ctx.iterCount,1,path);
  };
}
