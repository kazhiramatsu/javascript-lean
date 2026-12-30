import assert from "node:assert/strict";
import { makeObserver, noFailure, sameChecks, bindings } from "./try-flow.mjs";
import { select } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/global-code/S10.1.7_A1_T1.js",{"sha256":"f2b5599591d343d4512aca11808d2d6a010b493e02bced1af3068ffadf1936e7","kind":"self","probes":1,"profile":"globalTop"}],
  ["test/language/global-code/S10.4.1_A1_T1.js",{"sha256":"4e5722b98067ff00ea940ba5e8ba9efad18b99a40f2f36c792fa48fc7b9d5a24","kind":"var","probes":2,"profile":"globalTopSloppy"}],
  ["test/language/global-code/S10.4.1_A1_T2.js",{"sha256":"fb3ed31a4c6c3d3edb66de611dc3e9f4f767efcae4b0a8344c7f79046ab1d3c4","kind":"implicit","probes":2,"profile":"globalTopSloppy"}],
  ["test/language/global-code/block-decl-strict.js",{"sha256":"4c2f997728b2cc12ac2284e56b606e877220d864145aa182114b4362121482e7","kind":"block","probes":2,"profile":"globalTopStrict"}],
  ["test/language/global-code/switch-case-decl-strict.js",{"sha256":"2c025b19832ebdd0f7e21dfa7e00c1e048a1cbae37892bd9c1e73406213728fb","kind":"case","probes":2,"profile":"globalTopStrict"}],
  ["test/language/global-code/switch-dflt-decl-strict.js",{"sha256":"02d7bfc74af233ccbfb3f85704133aad04669dc0ba5c755b1fe4b964900a45be","kind":"default","probes":2,"profile":"globalTopStrict"}],
  ["test/language/global-code/unscopables-ignored.js",{"sha256":"c9ac04bfa6d509b0ae4ac342d86d180c73ebe7ce2f9a25074a7c71cbcddf391b","kind":"lookup","probes":1,"profile":"globalTop"}],
]);


function monitor(ctx,row,mode,spec) {
  const { path } = row;
  const { kind } = spec;
  const ref = ctx.ReferenceError;
  const U = ctx.Symbol.unscopables;
  const globals = new Set(Reflect.ownKeys(ctx));
  for (const k of [U,"x","callCount","test262","f"]) assert.equal(k in ctx,false,path);
  if (spec.profile === "globalTopStrict") assert.equal(mode,"strict",path);
  if (spec.profile === "globalTopSloppy") assert.equal(mode,"sloppy",path);
  const noError = noFailure(ctx,path);
  const compare = sameChecks(ctx,path, kind === "lookup" ? [
    [0,0,"Did not reference @@unscopables property of global object"]
  ] : []);
  const errors = new Set();
  let probes = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(target,self,args) {
      assert.equal(spec.profile,"globalTopStrict",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ref,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal("f" in ctx,false,path);
      const callback = new Proxy(args[1],{
        apply(fn,receiver,argv) {
          assert.equal(argv.length,0,path);
          try {
            Reflect.apply(fn,receiver,argv);
          } catch (error) {
            assert.equal(Object.getPrototypeOf(error),ref.prototype,path);
            assert.ok(!errors.has(error),path);
            errors.add(error);
            throw error;
          }
          assert.fail(path);
        }
      });
      const out = Reflect.apply(target,self,[args[0],callback]);
      assert.equal(out,undefined,path);
      assert.equal(errors.size,++probes,path);
      return out;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    noError();
    compare();
    assert.equal(probes,spec.profile === "globalTopStrict" ? 2 : 0,path);
    const fresh = Reflect.ownKeys(ctx).filter(k=>!globals.has(k));
    const expected = kind === "var" ? [["x",1]] : kind === "lookup" ? [["callCount",0]] : [];
    bindings(ctx,path,["f","callCount","x"],new Map(expected));
    assert.equal(fresh.length,expected.length+(kind === "lookup" ? 2 : 0),path);
    assert.equal("f" in ctx,false,path);
    if (kind === "lookup") {
      const d = Object.getOwnPropertyDescriptor(ctx,U);
      assert.equal(typeof d.get,"function",path);
      assert.equal(d.set,undefined,path);
      assert.equal(d.enumerable,false,path);
      assert.equal(d.configurable,false,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,"test262"),
        {value:true,writable:true,enumerable:true,configurable:true},path);
      assert.equal(ctx.callCount,0,path);
    }
  };
}

export const globalTop = makeObserver(select(cases,"globalTop"),monitor);
export const globalTopSloppy = makeObserver(select(cases,"globalTopSloppy"),monitor);
export const globalTopStrict = makeObserver(select(cases,"globalTopStrict"),monitor);
