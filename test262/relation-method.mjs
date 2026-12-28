import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/instanceof/primitive-prototype-with-object.js",{sha256:"f8d5fba7e27a1d9d7d59d8ff7e46a3f2d2338e279a2210439a13eb92256a2592",profile:"relationMethod",kind:"invalid",probes:1}],
  ["test/language/expressions/instanceof/primitive-prototype-with-primitive.js",{sha256:"5fdf949b0f0184b1afe8ce839897002375ca97d49155150f82d56765627e1f45",profile:"relationMethod",kind:"stopped",probes:1}],
  ["test/language/expressions/instanceof/prototype-getter-with-object-throws.js",{sha256:"599134a63f18d860ad61ce20c3f28bf78c702d2f1778aea360ba8aee38f50ffc",profile:"relationMethod",kind:"fault",probes:2}],
  ["test/language/expressions/instanceof/prototype-getter-with-object.js",{sha256:"4a52a8b287fe5ec5f185c096ef09b52986a233dc46783560fda79e9b3c19d0ed",profile:"relationMethod",kind:"read",probes:3}],
  ["test/language/expressions/instanceof/prototype-getter-with-primitive.js",{sha256:"a516a47eb9e4e50bcbf802b8a593af9358c3169dfc47cb87aeab250fee7a7b80",profile:"relationMethod",kind:"skipped",probes:1}],
  ["test/language/expressions/instanceof/symbol-hasinstance-get-err.js",{sha256:"680abca682576f88bca1d03f9cf9c467139dec9ac1f50aaa1c1f3d8ea74b8423",profile:"relationMethod",kind:"abrupt",probes:1}],
  ["test/language/expressions/instanceof/symbol-hasinstance-invocation.js",{sha256:"052ed6d69b994367a31630b4d83a8b26761a25fc3bad1a128c01b251832d20f2",profile:"relationMethod",kind:"hook",probes:4}],
  ["test/language/expressions/instanceof/symbol-hasinstance-not-callable.js",{sha256:"995c2afb12f34ec49c98ff1aaa71a9a0f4e38714fc0ccfea98e8f89dacf6e879",profile:"relationMethod",kind:"absent",probes:1}],
  ["test/language/expressions/instanceof/symbol-hasinstance-to-boolean.js",{sha256:"422803b0a4c91eebb048974f3d888aeb020635de532f3cd92f1e71218dbd18af",profile:"relationMethod",kind:"boolean",probes:9}],
]);

function install(ctx,{path},mode,{ kind, probes }) {
  const proto = ctx.Function.prototype;
  const key = ctx.Symbol.hasInstance;
  const intrinsic = proto[key];
  const typeError = ctx.TypeError;
  const harnessError = ctx.Test262Error;
  const equal = (actual,expected) => assert.equal(actual,expected,path);
  const data = (obj,key,value) => expectData(path,obj,key,value,true,true,true);
  const getter = (obj,key) => {
    const d = Object.getOwnPropertyDescriptor(obj,key);
    assert.ok(d,path);
    equal(typeof d.get,"function"); equal(d.set,undefined);
    equal(d.enumerable,false); equal(d.configurable,false);
  };
  const booleans = [false,false,true,false,true,false,true,true,true];
  let checks = 0, throws = 0, same = 0, bare = 0;
  const methods = new Set();
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      checks++;
      const n = same++;
      let expected;
      if (kind === "boolean") {
        assert.ok(n < booleans.length,path);
        expected = booleans[n];
        const handler = ctx.F[key];
        data(ctx.F,key,handler);
        equal(typeof handler,"function");
        equal(methods.has(handler),false);
        methods.add(handler);
      } else if (kind === "hook") {
        assert.ok(n < 4,path);
        expected = [1,ctx.F,1,0][n];
      } else {
        assert.ok(["read","fault","stopped","skipped"].includes(kind),path);
        equal(n,0);
        expected = false;
      }
      const getterProbe = kind === "read" || kind === "fault";
      equal(args.length,getterProbe ? 3 : 2);
      if (getterProbe) {
        equal(typeof args[2],"string"); equal(ctx.getterCalled,false);
        if (kind === "fault") equal(throws,1);
      }
      equal(args[0],expected); equal(args[1],expected);
      const r = Reflect.apply(fn,self,args);
      equal(r,undefined);
      return r;
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      checks++; throws++;
      assert.ok(["invalid","fault","abrupt","absent"].includes(kind),path);
      equal(throws,1); equal(same,0);
      const expected = kind === "fault" ? ctx.DummyError :
        kind === "abrupt" ? harnessError : typeError;
      equal(args.length,2); equal(args[0],expected); equal(typeof args[1],"function");
      const expectedProto = expected.prototype;
      let started = 0, caught = 0;
      const wrapped = new Proxy(args[1],{
        apply(cb,receiver,xs) {
          started++;
          equal(xs.length,0);
          try { return Reflect.apply(cb,receiver,xs); }
          catch (e) {
            caught++;
            equal(Object.getPrototypeOf(e),expectedProto);
            equal(e.constructor,expected);
            if (kind === "fault") {
              equal(ctx.getterCalled,true); equal(same,1);
            }
            throw e;
          }
        }
      });
      const result = Reflect.apply(fn,self,[expected,wrapped]);
      equal(started,1); equal(caught,1); equal(result,undefined);
      return result;
    }
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      checks++; bare++;
      equal(kind,"read"); equal(same,1); equal(ctx.getterCalled,true);
      equal(args.length,2); equal(args[0],true); equal(typeof args[1],"string");
      const result = Reflect.apply(fn,self,args);
      equal(result,undefined);
      return result;
    }
  });
  return result => {
    equal(result,undefined); equal(checks,probes);
    equal(proto[key],intrinsic);
    switch (kind) {
      case "invalid": data(proto,"prototype",""); break;
      case "stopped": data(proto,"prototype",true); equal(ctx.result,false); break;
      case "fault": getter(proto,"prototype"); equal(ctx.getterCalled,true); equal(throws,1); break;
      case "read": getter(proto,"prototype"); equal(ctx.result,true); equal(bare,2); break;
      case "skipped": getter(proto,"prototype"); equal(ctx.result,false); equal(same,1); break;
      case "abrupt": getter(ctx.F,key); equal(throws,1); break;
      case "absent": data(ctx.F,key,null); equal(throws,1); break;
      case "boolean": equal(methods.size,9); break;
      case "hook":
        data(ctx.F,key,ctx.F[key]);
        equal(typeof ctx.F[key],"function");
        equal(ctx.callCount,1); equal(ctx.thisValue,ctx.F);
        expectData(path,ctx.args,"length",1,true,false,true);
        data(ctx.args,"0",0);
        break;
      default: assert.fail(path);
    }
  };
}

export const relationMethod = makeObserver(cases,install);
