import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";

import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/optional-chaining/new-target-optional-call.js",{"sha256":"ccec252ee271165b065bb9cbb51f6384bfbd4d9750ada660ec7d3d46a3d8168b","kind":"target","probes":2}],
  ["test/language/expressions/optional-chaining/super-property-optional-call.js",{"sha256":"7a9d656f1fa1b77f1057c841aed086ca13db42135106833f6de09e02571564da","kind":"super","probes":2}],
]);


const names = ["Base","Foo","called","context","foo","newTargetContext"];
const target = new Script("[called,context,newTargetContext]");
const parent = new Script("[called,context,foo,Base,Foo]");
const global = new Script("globalThis");

function monitor(ctx,row,mode,spec) {
  const {path} = row;
  const {kind,probes} = spec;
  const proto = ctx.Object.prototype;
  const fn = ctx.Function.prototype;
  const realm = global.runInContext(ctx,{timeout:1000});
  for (const x of names) assert.equal(x in ctx,false,path);
  const clean = noFailure(ctx,path);
  let calls = 0;
  const check = (idx,fn,receiver,args) => {
    assert.equal(calls,idx,path);
    assert.equal(args.length,idx+1,path);
    for (const x of args) assert.equal(x,true,path);
    const out = Reflect.apply(fn,receiver,args);
    assert.equal(out,undefined,path);
    calls++;
    return out;
  };
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply:(...xs) => check(1,...xs)});
  ctx.assert = new Proxy(ctx.assert,{apply:(...xs) => check(0,...xs)});
  let fresh;
  let constructs = 0;
  if (kind === "target") {
    ctx.Reflect.construct = new Proxy(ctx.Reflect.construct,{
      apply(intrinsic,receiver,args) {
        constructs++;
        assert.equal(args.length,3,path);
        assert.equal(args[0],ctx.Foo,path);
        assert.ok(Array.isArray(args[1]),path);
        assert.equal(args[1].length,0,path);
        assert.equal(args[2],ctx.Base,path);
        fresh = Reflect.apply(intrinsic,receiver,args);
        assert.equal(Object.getPrototypeOf(fresh),ctx.Base.prototype,path);
        assert.notEqual(Object.getPrototypeOf(fresh),ctx.Foo.prototype,path);
        return fresh;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    clean();
    assert.equal(calls,probes,path);
    if (kind === "target") {
      assert.equal(constructs,1,path);
      bindings(ctx,path,names,new Map([["Base",ctx.Base],["Foo",ctx.Foo]]));
      const [called,actual,expected] = target.runInContext(ctx,{timeout:1000});
      assert.equal(called,true,path);
      assert.equal(actual,expected,path);
      assert.equal(actual,mode === "strict" ? undefined : realm,path);
      assert.notEqual(actual,fresh,path);
      assert.equal(ctx.Base.length,0,path);
      assert.equal(ctx.Foo.length,1,path);
      assert.equal(Object.getPrototypeOf(ctx.Base),fn,path);
      assert.equal(Object.getPrototypeOf(ctx.Foo),fn,path);
    } else {
      assert.equal(kind,"super",path);
      bindings(ctx,path,names,new Map());
      const [called,actual,foo,base,child] = parent.runInContext(ctx,{timeout:1000});
      assert.equal(called,true,path);
      assert.equal(actual,foo,path);
      assert.notEqual(actual,child.prototype,path);
      assert.notEqual(actual,base.prototype,path);
      assert.equal(Object.getPrototypeOf(foo),child.prototype,path);
      assert.equal(Object.getPrototypeOf(child.prototype),base.prototype,path);
      assert.equal(Object.getPrototypeOf(base.prototype),proto,path);
      assert.equal(Object.getPrototypeOf(child),base,path);
      assert.equal(Object.getPrototypeOf(base),fn,path);
      assert.notEqual(child.prototype.method,base.prototype.method,path);
      for (const owner of [base,child]) {
        const m = owner.prototype.method;
        expectData(path,owner.prototype,"method",m,true,false,true);
        assert.equal(Object.getPrototypeOf(m),fn,path);
        assert.equal(m.name,"method",path);
        assert.equal(m.length,0,path);
        assert.equal(Object.hasOwn(m,"prototype"),false,path);
      }
    }
  };
}

export const chainReceiver = makeObserver(cases,monitor);
