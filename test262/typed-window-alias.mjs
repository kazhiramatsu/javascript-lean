import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/(slice|subarray)\/(BigInt\/)?result-(does-not-copy-ordinary-properties|is-new-instance-from-same-ctor|is-new-instance-with-shared-buffer)\.js$/;

function script(path) {
  const match = directory.exec(path);
  if (!match) return;
  const method = match[1], big = !!match[2], own = match[3].startsWith("does-");
  if (method === "slice" && !own) return;
  return {big,method,own,writes:match[3].endsWith("shared-buffer"),
    profile:own ? "typedWindowAlias" : "typedWindowAliasValues"};
}

export function typedWindowAliasProfile(path) {
  return script(path)?.profile;
}

export function typedWindowAliasMetadata(row,profile) {
  const spec = script(row.path);
  assert.ok(spec && profile === spec.profile,row.path);
  const features = [...(spec.big ? ["BigInt"] : []),"TypedArray"];
  const includes = ["testTypedArray.js",...(spec.own ? [] : ["compareArray.js"])];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedWindowAliasPlan(row,source,harness,profile) {
  typedWindowAliasMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,script(row.path));
}

function observe(ctx,path,{big,method,own,writes}) {
  const roster = factoryRoster(ctx,big,false,writes);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const scalar = n => big ? BigInt(n) : n;
  const first = own ? 0 : 1;
  const input = (own ? [41,42,43,44] : [40,41,42,43]).map(scalar);
  const counts = writes ? 2 : own ? 0 : 1, used = new Set();
  let visits = 0, calls = 0, current;
  function fresh(x) {
    assert.ok(!used.has(x),path);
    used.add(x);
  }

  // In the second realm, interpose directly on the receiver and its
  // concrete constructor. A hook only on %TypedArray% can remain unobserved
  // on native views. Both lookups delegate to the original prototype with
  // the actual receiver. Keep the native constructor and its overloads.
  function relay(src,C) {
    const species = ctx.Symbol.species;
    assert.ok(!Object.hasOwn(src,"constructor") && !Object.hasOwn(C,species),path);
    assert.equal(Object.getPrototypeOf(C),ctx.TypedArray,path);
    Object.defineProperty(src,"constructor",{configurable:true,get() {
      assert.equal(this,src,path);
      assert.equal(current.phase,"invoke",path);
      const result = Reflect.get(Object.getPrototypeOf(src),"constructor",this);
      assert.equal(result,C,path);
      current.phase = "constructor";
      return result;
    }});
    Object.defineProperty(C,species,{configurable:true,get() {
      assert.equal(this,C,path);
      assert.equal(current.phase,"constructor",path);
      const result = Reflect.get(Object.getPrototypeOf(C),species,this);
      assert.equal(result,C,path);
      current.phase = "selected";
      return result;
    }});
    return () => {
      delete C[species];
      delete src.constructor;
    };
  }
  const proto = ctx.TypedArray.prototype;
  proto[method] = new Proxy(proto[method],{
    apply(fn,src,args) {
      const {C} = current;
      assert.equal(current.phase,"built",path);
      assert.deepEqual(Array.from(args),method === "slice" ? [] : [first],path);
      fresh(src);
      fresh(src.buffer);
      const buffer = src.buffer;
      assert.equal(Object.getPrototypeOf(src),C.prototype,path);
      assert.equal(src.constructor,C,path);
      assert.equal(src.byteOffset,0,path);
      assert.deepEqual(Array.from(src),input,path);
      assert.equal(Object.hasOwn(src,"foo"),own,path);
      if (own) {
        const property = Object.getOwnPropertyDescriptor(src,"foo");
        assert.deepEqual([property.value,property.writable,property.enumerable,property.configurable],
          [42,true,true,true],path);
      }
      current.phase = "invoke";
      const reset = relay(src,C);
      let dst;
      try { dst = Reflect.apply(fn,src,args); }
      finally { reset(); }
      assert.equal(current.phase,"selected",path);
      fresh(dst);
      assert.equal(Object.getPrototypeOf(dst),C.prototype,path);
      assert.equal(dst.constructor,C,path);
      assert.ok(dst instanceof C,path);
      assert.equal(Object.hasOwn(dst,"foo"),false,path);
      if (own) assert.equal(src.foo,42,path);
      assert.equal(dst.buffer === buffer,method === "subarray",path);
      if (method === "slice") fresh(dst.buffer);
      assert.equal(src.buffer,buffer,path);
      assert.equal(dst.byteOffset,first*C.BYTES_PER_ELEMENT,path);
      assert.deepEqual(Array.from(src),input,path);
      assert.deepEqual(Array.from(dst),input.slice(first),path);
      Object.assign(current,{src,dst,buffer,phase:"ready"});
      return dst;
    }
  });

  if (!own) ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      assert.equal(current.phase,"ready",path);
      const {src,dst,buffer} = current;
      const i = current.compared++;
      assert.ok(i < counts,path);
      const expected = input.slice();
      if (writes) expected[1] = scalar(100);
      if (writes && i === 1) expected[2] = scalar(111);
      const shifted = expected.slice(1), view = writes && i === 0;
      assert.equal(src.buffer,buffer,path);
      assert.equal(dst.buffer,buffer,path);
      assert.deepEqual(Array.from(src),expected,path);
      assert.deepEqual(Array.from(dst),shifted,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],view ? dst : src,path);
      assert.ok(Array.isArray(args[1]),path);
      assert.deepEqual(Array.from(args[1]),view ? shifted : expected,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      return result;
    }
  });

  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(args.length,writes ? 4 : 1,path);
      if (writes) {
        assert.equal(args[1],null,path);
        assert.equal(args[2],null,path);
        assert.deepEqual(Array.from(args[3]),["immutable"],path);
      }
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          current = {C:row.ctor,phase:"begin",compared:0};
          const make = new Proxy(pair[1],{
            apply(factory,receiver,values) {
              assert.equal(current.phase,"begin",path);
              assert.equal(values.length,1,path);
              assert.ok(Array.isArray(values[0]),path);
              assert.deepEqual(Array.from(values[0]),input,path);
              const value = Reflect.apply(factory,receiver,values);
              current.phase = "built";
              return value;
            }
          });
          const result = Reflect.apply(body,that,[row.ctor,make]);
          assert.deepEqual([current.phase,current.compared],["ready",counts],path);
          current = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,visits],[1,roster.length],path);
  };
}
