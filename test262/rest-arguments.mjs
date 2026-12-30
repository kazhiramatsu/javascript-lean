import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/rest-parameters/rest-index.js",{"sha256":"637882c3e67e9fd2390f09268cc2aac182e895306d90e5facfc582b5536b152e","kind":"index","probes":6,"profile":"restArguments"}],
  ["test/language/rest-parameters/rest-parameters-apply.js",{"sha256":"7edaa1de6cf3f9daa583161287a246ad21ec2b6bfc25973908075643380573b1","kind":"apply","probes":4,"profile":"restArguments"}],
  ["test/language/rest-parameters/rest-parameters-call.js",{"sha256":"e0678892347dda21d5e57d41f8c4fae5aed9635c67ce6e7edfeaf57669677eed","kind":"call","probes":3,"profile":"restArguments"}],
  ["test/language/rest-parameters/rest-parameters-produce-an-array.js",{"sha256":"c29da74bdd7e2c98ca8560fd9abd1bae48c4d5b6dfbe0aa8180c26d764016e41","kind":"shape","probes":2,"profile":"restArguments"}],
]);

const messages = {
  "index": [
    "`(function(...args) { return args.length; })(1,2,3,4,5)` returns `5`",
    "`(function(a, ...args) { return args.length; })(1,2,3,4,5)` returns `4`",
    "`(function(a, b, ...args) { return args.length; })(1,2,3,4,5)` returns `3`",
    "`(function(a, b, c, ...args) { return args.length; })(1,2,3,4,5)` returns `2`",
    "`(function(a, b, c, d, ...args) { return args.length; })(1,2,3,4,5)` returns `1`",
    "`(function(a, b, c, d, e, ...args) { return args.length; })(1,2,3,4,5)` returns `0`"
  ],
  "apply": [
    "`af.apply(null, [])` returns `0`",
    "`af.apply(null, [1])` returns `1`",
    "`af.apply(null, [1, 2])` returns `2`",
    "`af.apply(null, [1, ,2])` returns `3`"
  ],
  "call": [
    "`af.call(null)` returns `0`",
    "`af.call(null, 1)` returns `1`",
    "`af.call(null, 1, 2)` returns `2`"
  ],
  "shape": [
    "The value of `a.constructor` is `Array`",
    "`Array.isArray(a)` returns `true`"
  ]
};
const lengths = {index:[5,4,3,2,1,0],apply:[0,1,2,3],call:[0,1,2]};

function monitor(ctx,{path},_mode,{kind,probes}) {
  const fresh = new Set(Reflect.ownKeys(ctx));
  assert.equal("af" in ctx,false,path);
  const array = ctx.Array, arrayProto = array.prototype, fnProto = ctx.Function.prototype;
  const pass = noFailure(ctx,path);
  let seen = 0, forwarded = 0, branded = 0;
  if (kind === "call" || kind === "apply") {
    fnProto[kind] = new Proxy(fnProto[kind],{
      apply(fn,receiver,args) {
        if (receiver !== ctx.af) return Reflect.apply(fn,receiver,args);
        const n = forwarded++;
        assert.equal(seen,n,path);
        assert.equal(args[0],null,path);
        if (kind === "apply") {
          assert.equal(args.length,2,path);
          const input = args[1];
          assert.equal(Object.getPrototypeOf(input),arrayProto,path);
          assert.equal(Array.isArray(input),true,path);
          assert.equal(input.length,n,path);
          for (let i = 0; i < n; i++) {
            const hole = n === 3 && i === 1;
            assert.equal(Object.hasOwn(input,i),!hole,path);
            assert.equal(i in input,!hole,path);
            assert.equal(input[i],hole ? undefined : i === 0 ? 1 : 2,path);
          }
        } else {
          assert.equal(args.length,n+1,path);
          for (let i = 0; i < n; i++) assert.equal(args[i+1],i+1,path);
        }
        const output = Reflect.apply(fn,receiver,args);
        assert.equal(output,n,path);
        return output;
      }
    });
  }
  if (kind === "shape") {
    array.isArray = new Proxy(array.isArray,{
      apply(fn,self,args) {
        assert.equal(++branded,1,path);
        assert.equal(seen,1,path);
        assert.equal(self,array,path);
        assert.equal(args.length,1,path);
        const xs = args[0];
        assert.equal(Object.getPrototypeOf(xs),arrayProto,path);
        assert.equal(Object.hasOwn(xs,"constructor"),false,path);
        assert.equal(xs.constructor,array,path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(xs,"length"),
          {value:1,writable:true,enumerable:false,configurable:false},path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(xs,"0"),
          {value:1,writable:true,enumerable:true,configurable:true},path);
        const out = Reflect.apply(fn,self,args);
        assert.equal(out,true,path);
        return out;
      }
    });
    ctx.assert = new Proxy(ctx.assert,{
      apply(fn,self,args) {
        assert.equal(branded,1,path);
        assert.equal(seen,1,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],true,path);
        assert.equal(args[1],messages.shape[seen++],path);
        return Reflect.apply(fn,self,args);
      }
    });
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.ok(seen < (kind === "shape" ? 1 : probes),path);
      const value = kind === "shape" ? array : lengths[kind][seen];
      assert.equal(args.length,3,path);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      assert.equal(args[2],messages[kind][seen++],path);
      return Reflect.apply(fn,self,args);
    }
  });
  return result => {
    pass();
    assert.equal(result,undefined,path);
    assert.equal(seen,probes,path);
    assert.equal(forwarded,kind === "call" || kind === "apply" ? probes : 0,path);
    assert.equal(branded,kind === "shape" ? 1 : 0,path);
    const expected = new Map();
    if (kind !== "index") {
      assert.equal(Object.getPrototypeOf(ctx.af),fnProto,path);
      assert.equal(ctx.af.name,"af",path);
      assert.equal(ctx.af.length,0,path);
      assert.equal(ctx.af.prototype.constructor,ctx.af,path);
      expected.set("af",ctx.af);
    }
    assert.equal(Reflect.ownKeys(ctx).filter(key => !fresh.has(key)).length,expected.size,path);
    bindings(ctx,path,["af"],expected);
  };
}

export const restArguments = makeObserver(cases,monitor);
