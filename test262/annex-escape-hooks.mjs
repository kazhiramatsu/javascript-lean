import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/annexB/built-ins/escape/to-primitive-err.js",{"sha256":"e4cd3e27d2a3798a3388f25c85d1d1c5cb56dd2b1de29006b9b32008951b746e","kind":"escape","probes":1,"profile":"annexEscapeHooks","hook":"object"}],
  ["test/annexB/built-ins/escape/to-primitive-observe.js",{"sha256":"581b848e35bce27821bb8f4f0bd1d43aae487a3166a34ea7aac553cce6b51e17","kind":"escape","probes":1,"profile":"annexEscapeHooks","hook":"text"}],
  ["test/annexB/built-ins/escape/to-string-err-symbol.js",{"sha256":"b844561a5a47bf12455fbe5192ceea5c7183e30a8d955e12aa62070cc43cb342","kind":"escape","probes":1,"profile":"annexEscapeHooks","hook":"symbol"}],
  ["test/annexB/built-ins/escape/to-string-err.js",{"sha256":"b6412d30a8542bbb00e9757c00e326dc007677b7dd351b2750ded5a77e2fe27a","kind":"escape","probes":1,"profile":"annexEscapeHooks","hook":"throw"}],
  ["test/annexB/built-ins/escape/to-string-observe.js",{"sha256":"aaf3d16641c752ecf3380fc32f4037b02ede3e7b96e46064fa7f5d821460dc2d","kind":"escape","probes":3,"profile":"annexEscapeHooks","hook":"order"}],
  ["test/annexB/built-ins/unescape/to-primitive-err.js",{"sha256":"da9e2e1c4f828152b3913ae8f79b4b820aa79d92f4666a02d2b71d42f8e5ef9a","kind":"unescape","probes":1,"profile":"annexEscapeHooks","hook":"object"}],
  ["test/annexB/built-ins/unescape/to-primitive-observe.js",{"sha256":"c5099e0fd8d92e7f3207b8a80695182b379ad7c569df868effd439a08666bbb2","kind":"unescape","probes":1,"profile":"annexEscapeHooks","hook":"text"}],
  ["test/annexB/built-ins/unescape/to-string-err-symbol.js",{"sha256":"a0463e32761bbd7bbb4caeb9fe1216c3a4f9939173e8b555f8f90b72245754d4","kind":"unescape","probes":1,"profile":"annexEscapeHooks","hook":"symbol"}],
  ["test/annexB/built-ins/unescape/to-string-err.js",{"sha256":"fab6e020304c3df9326fb3df3bd832a8a658275ab51621539bcc25c16c40683b","kind":"unescape","probes":1,"profile":"annexEscapeHooks","hook":"throw"}],
  ["test/annexB/built-ins/unescape/to-string-observe.js",{"sha256":"ecdfbdd1d09470c640803055afb6ef5c394d5d00ec5c3bcf8047873da7703f11","kind":"unescape","probes":3,"profile":"annexEscapeHooks","hook":"order"}],
]);

const outputs = ["toString","valueOf","toStringvalueOf"];
const lookup = { object:["exotic"], text:["exotic"], symbol:[], throw:["toString"],
  order:["toString","valueOf","toString","valueOf"] };

function auxiliary(ctx,spec,path) {
  const [checks,TestError,Type,exotic] = new Script(
    "[assert,Test262Error,TypeError,Symbol.toPrimitive]"
  ).runInContext(ctx,{timeout:1000});
  const {kind,hook} = spec;
  const calls = [], receivers = [];
  let attempts = 0, caught = 0, abrupt, raised;
  checks.throws = (Ctor,callback) => {
    assert.equal(Ctor,hook === "throw" ? TestError : Type,path);
    let error;
    try { Reflect.apply(callback,undefined,[]); }
    catch (e) { error = e; }
    assert.notEqual(error,undefined,path);
    assert.equal(Object.getPrototypeOf(error),Ctor.prototype,path);
    assert.equal(error,abrupt,path);
    caught++;
  };
  ctx[kind] = new Proxy(ctx[kind],{
    apply(native,base,args) {
      const i = attempts++;
      assert.equal(args.length,1,path);
      const target = args[0];
      const saved = [];
      if (hook === "symbol") {
        assert.equal(typeof target,"symbol",path);
        assert.equal(target,ctx.s,path);
        assert.equal(target.description,"",path);
      } else {
        assert.equal(target,ctx.obj,path);
        assert.ok(!receivers.includes(target),path);
        receivers.push(target);
        if (hook === "order") assert.equal(ctx.log,"",path);
        for (const key of ["toString","valueOf",exotic]) {
          const desc = Object.getOwnPropertyDescriptor(target,key);
          if (!desc || typeof desc.value !== "function") continue;
          const tag = key === exotic ? "exotic" : key;
          const proxy = new Proxy(desc.value,{
            apply(fn,self,xs) {
              calls.push(tag);
              assert.equal(self,target,path);
              assert.equal(xs.length,key === exotic ? 1 : 0,path);
              if (key === exotic) assert.equal(xs[0],"string",path);
              let result;
              try { result = Reflect.apply(fn,self,xs); }
              catch (e) { raised=e; throw e; }
              if (hook === "text") assert.equal(result,"success",path);
              if (hook === "object") assert.equal(typeof result,"function",path);
              if (hook === "order") {
                if (i === 2 && tag === "toString") {
                  assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
                  assert.equal(Reflect.ownKeys(result).length,0,path);
                } else assert.equal(result,undefined,path);
              }
              return result;
            }
          });
          saved.push([key,desc]);
          Object.defineProperty(target,key,{...desc,value:proxy});
        }
      }
      try {
        const out = Reflect.apply(native,base,args);
        assert.ok(hook === "text" || hook === "order",path);
        assert.equal(out,hook === "text" ? "success" : "undefined",path);
        if (hook === "order") assert.equal(ctx.log,outputs[i],path);
        return out;
      } catch (e) {
        abrupt=e;
        if (hook === "throw") {
          assert.equal(abrupt,raised,path);
          assert.equal(Object.getPrototypeOf(e),TestError.prototype,path);
        } else {
          assert.ok(hook === "symbol" || hook === "object",path);
          assert.equal(Object.getPrototypeOf(e),Type.prototype,path);
          assert.equal(raised,undefined,path);
        }
        throw e;
      } finally {
        for (const [key,desc] of saved) Object.defineProperty(target,key,desc);
      }
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(attempts,spec.probes,path);
    assert.equal(caught,hook === "order" || hook === "text" ? 0 : 1,path);
    assert.deepEqual(calls,lookup[hook],path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  const {hook,kind} = spec;
  const original = ctx[kind];
  assert.equal(original.name,kind,path);
  assert.equal(original.length,1,path);
  const expected = hook === "order" ? outputs : hook === "text" ? ["success"] : [];
  let same = 0, caught = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(args.length,2,path);
      assert.ok(same < expected.length,path);
      assert.equal(args[0],expected[same],path);
      assert.equal(args[1],expected[same++],path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],hook === "throw" ? ctx.Test262Error : ctx.TypeError,path);
      const callback = new Proxy(args[1],{
        apply(test,base,xs) {
          try { return Reflect.apply(test,base,xs); }
          catch (e) {
            assert.equal(Object.getPrototypeOf(e),args[0].prototype,path);
            caught++;
            throw e;
          }
        }
      });
      return Reflect.apply(fn,self,[args[0],callback]);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx[kind],original,path);
    assert.equal(same,expected.length,path);
    assert.equal(caught,expected.length === 0 ? 1 : 0,path);
    assert.equal(same+caught,spec.probes,path);
    if (hook === "order") assert.equal(ctx.log,outputs[2],path);
    instrument(row,mode,spec,source,other=>auxiliary(other,spec,path));
  };
}

export const annexEscapeHooks = makeObserver(cases,monitor);
