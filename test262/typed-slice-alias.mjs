import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const path = "test/built-ins/TypedArray/prototype/slice/speciesctor-return-same-buffer-with-offset.js";

export function typedSliceAliasProfile(name) {
  if (name === path) return "typedSliceAlias";
}

export function typedSliceAliasMetadata(row,profile) {
  assert.ok(profile === "typedSliceAlias" && row.path === path,row.path);
  const includes = ["testTypedArray.js","compareArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["Symbol.species","TypedArray"],includes,
      ["assert.js","sta.js",...includes]],path);
}

export function typedSliceAliasPlan(row,source,harness,profile) {
  typedSliceAliasMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx);
}

function observe(ctx) {
  const roster = factoryRoster(ctx,false,false,true);
  const input = [10,20,30,40,50,60];
  const result = [20,20,20,60];
  const after = [10,20,20,20,20,60];
  const helper = "testWithTypedArrayConstructors";
  const species = ctx.Symbol.species;
  const seen = new WeakSet();
  let visits = 0, calls = 0, current;
  const fresh = value => {
    assert.ok(!seen.has(value),path);
    seen.add(value);
  };

  const proto = ctx.TypedArray.prototype;
  proto.slice = new Proxy(proto.slice,{
    apply(fn,self,args) {
      const s = current;
      assert.equal(s.phase,"built",path);
      assert.equal(Object.getPrototypeOf(self),s.C.prototype,path);
      assert.deepEqual(Array.from(args),[1,4],path);
      assert.deepEqual(Array.from(self),input,path);
      const {buffer,byteOffset} = self;
      assert.equal(byteOffset,0,path);
      const width = s.C.BYTES_PER_ELEMENT;
      assert.equal(buffer.byteLength,6*width,path);
      fresh(self);
      fresh(buffer);
      const own = Object.getOwnPropertyDescriptor(self,"constructor");
      const table = own.value;
      const entry = Object.getOwnPropertyDescriptor(table,species);
      assert.ok(own.writable && own.enumerable && own.configurable,path);
      assert.ok(entry.writable && entry.enumerable && entry.configurable,path);
      fresh(table);
      fresh(entry.value);
      s.phase = "enter";
      const forward = new Proxy(entry.value,{
        construct(target,params,newTarget) {
          assert.equal(newTarget,forward,path);
          assert.equal(s.phase,"species",path);
          assert.deepEqual(Array.from(params),[3],path);
          const value = Reflect.construct(target,params,target);
          assert.equal(Object.getPrototypeOf(value),s.C.prototype,path);
          assert.equal(value.buffer,buffer,path);
          assert.equal(value.byteOffset,2*width,path);
          assert.equal(value.length,4,path);
          assert.deepEqual(Array.from(value),input.slice(2),path);
          assert.deepEqual(Array.from(self),input,path);
          fresh(value);
          s.phase = "constructed";
          s.value = value;
          return value;
        },
      });
      Object.defineProperty(self,"constructor",{configurable:true,get() {
        assert.equal(this,self,path);
        assert.equal(s.phase,"enter",path);
        s.phase = "lookup";
        return table;
      }});
      Object.defineProperty(table,species,{configurable:true,get(){
        assert.equal(this,table,path);
        assert.equal(s.phase,"lookup",path);
        s.phase = "species";
        return forward;
      }});
      let actual;
      try {
        actual = Reflect.apply(fn,self,args);
      } finally {
        Object.defineProperty(self,"constructor",own);
        Object.defineProperty(table,species,entry);
      }
      assert.equal(s.phase,"constructed",path);
      assert.equal(actual,s.value,path);
      assert.equal(actual.buffer,buffer,path);
      assert.deepEqual(Array.from(actual),result,path);
      assert.deepEqual(Array.from(self),after,path);
      s.phase = "returned";
      return actual;
    },
  });

  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      assert.equal(current.phase,"returned",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],current.value,path);
      assert.deepEqual(Array.from(args[1]),result,path);
      const value = Reflect.apply(fn,self,args);
      current.phase = "ready";
      return value;
    },
  });

  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          current = {C:row.ctor,phase:"begin"};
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
          assert.equal(current.phase,"ready",path);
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
