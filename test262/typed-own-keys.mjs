import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArrayConstructors\/internals\/OwnPropertyKeys\/(BigInt\/)?([^/]+)\.js$/;
const styles = new Map([
  ["integer-indexes","bare"],
  ["integer-indexes-and-string-keys","words"],
  ["integer-indexes-and-string-and-symbol-keys-","both"],
  ["not-enumerable-keys","hidden"]
]);
function scenario(path) {
  const [,family,stem] = directory.exec(path) ?? [];
  const style = styles.get(stem);
  if (style) return {path,style,big:!!family};
}

export const typedOwnKeysProfile = path => scenario(path) ? "typedOwnKeys" : undefined;

export function typedOwnKeysMetadata(row,profile) {
  const info = scenario(row.path);
  assert.ok(info && profile === "typedOwnKeys",row.path);
  const symbols = info.style === "both" || info.style === "hidden";
  const features = [...(info.big ? ["BigInt"] : []),"Reflect",...(symbols ? ["Symbol"] : []),"TypedArray"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js","compareArray.js"],
      Array.from(helpers.keys())],row.path);
}

export function typedOwnKeysPlan(row,source,harness,profile) {
  typedOwnKeysMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,scenario(row.path));
}

function observe(ctx,{path,style,big}) {
  const name = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big);
  const holder = Object.getPrototypeOf(ctx.Uint8Array.prototype);
  const hidden = style === "hidden", bare = style === "bare";
  const lengths = hidden ? [0] : bare ? [3,4,2,0] : [3,2];
  const prefix = big ? [42n,42n,42n] : [42,42,42];
  const fresh = new Set();
  let calls = 0, cursor = 0, active, names;
  function allocated(object) {
    assert.ok(!fresh.has(object),path);
    fresh.add(object);
  }
  const proto = ctx.Reflect;
  proto.ownKeys = new Proxy(proto.ownKeys,{
    apply(fn,self,args) {
      assert.equal(self,proto,path);
      assert.equal(args.length,1,path);
      assert.equal(active.phase,"ready",path);
      const value = args[0], i = active.i;
      allocated(value);
      assert.equal(Object.getPrototypeOf(value),active.ctor.prototype,path);
      assert.equal(value.length,lengths[i],path);
      assert.equal(value.byteOffset,lengths[i] === 2 ? 2*active.ctor.BYTES_PER_ELEMENT : 0,path);
      if (i === 0 && !hidden) prefix.forEach((item,k) => assert.equal(value[k],item,path));
      for (const key of names) {
        const desc = Object.getOwnPropertyDescriptor(value,key);
        assert.deepEqual([desc.value,desc.writable,desc.enumerable,desc.configurable],
          [42,!hidden,!hidden,!hidden],path);
      }
      const keys = Reflect.apply(fn,self,args);
      allocated(keys);
      assert.equal(Object.getPrototypeOf(keys),ctx.Array.prototype,path);
      assert.ok(Array.isArray(keys),path);
      const expected = Array.from({length:lengths[i]},(_,j) => String(j)).concat(names);
      assert.deepEqual(Array.from(keys),expected,path);
      active.keys = keys;
      active.phase = "compare";
      return keys;
    }
  });
  ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      assert.equal(active.phase,"compare",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],active.keys,path);
      assert.deepEqual(Array.from(args[1]),Array.from(active.keys),path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      active.i++;
      active.phase = active.i === lengths.length ? "done" : lengths[active.i] ? "make" : "ready";
      return result;
    }
  });
  ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,1,path);
      if (!hidden && !bare) {
        assert.equal(holder[3],42,path);
        assert.equal(holder.bar,42,path);
      }
      names = hidden ? ["test262",ctx.s] : bare ? [] :
        ["test262","ecma262",...(style === "both" ? [ctx.s1,ctx.s2] : [])];
      if (hidden) assert.equal(typeof ctx.s,"symbol",path);
      if (style === "both") {
        assert.equal(typeof ctx.s1,"symbol",path);
        assert.equal(typeof ctx.s2,"symbol",path);
        assert.notEqual(ctx.s1,ctx.s2,path);
      }
      args[0] = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {i:0,phase:hidden ? "ready" : "make",ctor:row.ctor};
          const make = new Proxy(pair[1],{
            apply(factory,that,input) {
              assert.equal(active.phase,"make",path);
              assert.equal(input.length,1,path);
              if (active.i === 0) assert.deepEqual(Array.from(input[0]),prefix,path);
              else assert.equal(input[0],4,path);
              const supplied = Reflect.apply(factory,that,input);
              active.phase = "ready";
              return supplied;
            }
          });
          const result = Reflect.apply(body,receiver,[pair[0],make]);
          assert.deepEqual([active.i,active.phase],[lengths.length,"done"],path);
          active = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor],[1,roster.length],path);
  };
}
