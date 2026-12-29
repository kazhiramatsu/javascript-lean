import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const methods = new Map([
  ["test/built-ins/TypedArray/prototype/toReversed/this-value-invalid.js","toReversed"],
  ["test/built-ins/TypedArray/prototype/toSorted/this-value-invalid.js","toSorted"],
  ["test/built-ins/TypedArray/prototype/with/this-value-invalid.js","with"],
]);

export function typedChangeInvalidProfile(path) {
  const method = methods.get(path);
  if (method) return method === "with" ? "typedChangeBorrow" : "typedChangeInvalid";
}

export function typedChangeInvalidMetadata(row,profile) {
  assert.ok(methods.has(row.path) && profile === typedChangeInvalidProfile(row.path),row.path);
  const includes = profile === "typedChangeBorrow" ? ["testTypedArray.js"] :
    ["detachArrayBuffer.js","testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["TypedArray","change-array-by-copy"],
      includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedChangeInvalidPlan(row,source,harness,profile) {
  typedChangeInvalidMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,methods.get(row.path));
}

const bufferFactories = ["bound makeArrayBuffer","bound makeResizableArrayBuffer",
  "bound makeGrownArrayBuffer","bound makeShrunkArrayBuffer"];

function observe(ctx,path,method) {
  const detach = method !== "with";
  const format = detach ? "entries" : "keys";
  const size = detach ? 10 : 9;
  const roster = detach ? factoryRoster(ctx,false,false,true).filter(f =>
    bufferFactories.includes(f.name)) : [];
  let rows, called = 0, entries = 0, visits = 0, s, assertion;
  ctx.Object[format] = new Proxy(ctx.Object[format],{
    apply(fn,self,args) {
      const result = Reflect.apply(fn,self,args);
      if (ctx.invalidValues && args[0] === ctx.invalidValues) {
        assert.equal(rows,undefined,path);
        const keys = Reflect.ownKeys(ctx.invalidValues);
        assert.equal(keys.length,size,path);
        assert.equal(keys[0],"12",path);
        assert.equal(result.length,size,path);
        rows = keys.map((key,i) => {
          const desc = Object.getOwnPropertyDescriptor(ctx.invalidValues,key);
          assert.ok(desc.writable && desc.configurable && desc.enumerable,path);
          if (detach) {
            assert.ok(Array.isArray(result[i]),path);
            assert.equal(result[i].length,2,path);
            assert.equal(result[i][0],key,path);
            assert.equal(result[i][1],desc.value,path);
          } else assert.equal(result[i],key,path);
          if (key === "Uint8Array.prototype") assert.equal(desc.value,ctx.Uint8Array.prototype,path);
          assert.equal(ctx.ArrayBuffer.isView(desc.value),false,path);
          return {key,value:desc.value};
        });
      }
      return result;
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(assertion,undefined,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.TypeError,path);
      if (s) assert.equal(s.phase,"detached",path);
      const message = s ? "array has a detached buffer" : rows[entries].key + " is not a valid TypedArray";
      assert.equal(args[2],message,path);
      assertion = "entered";
      const out = Reflect.apply(fn,self,args);
      assert.equal(assertion,"refused",path);
      assertion = undefined;
      if (s) s.phase = "checked";
      else entries++;
      return out;
    }
  });
  const proto = ctx.TypedArray.prototype;
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      assert.equal(assertion,"entered",path);
      assert.deepEqual(Array.from(args),detach ? [] : [0,0],path);
      if (s) {
        assert.equal(self,s.view,path);
        assert.equal(self.buffer,s.buffer,path);
        assert.equal(self.length,0,path);
        assert.equal(s.buffer.byteLength,0,path);
      } else {
        assert.equal(self,rows[entries].value,path);
      }
      try {
        Reflect.apply(fn,self,args);
      } catch (error) {
        assert.equal(error.constructor,ctx.TypeError,path);
        assertion = "refused";
        throw error;
      }
      assert.fail("invalid typed receiver accepted");
    }
  });
  if (detach) {
    ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
      apply(fn,self,args) {
        assert.equal(s.phase,"initialized",path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],s.buffer,path);
        const out = Reflect.apply(fn,self,args);
        assert.equal(s.buffer.byteLength,0,path);
        s.phase = "detached";
        return out;
      }
    });
  }
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      assert.ok(detach,path);
      assert.equal(++called,1,path);
      assert.equal(entries,size,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["arraybuffer"],path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[visits++];
          const C = row.ctor;
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],C,path);
          assert.equal(pair[1].name,row.name,path);
          s = {phase:"entered"};
          const make = new Proxy(pair[1],{
            apply(factory,receiver,values) {
              assert.equal(s.phase,"entered",path);
              assert.deepEqual(Array.from(values),[8],path);
              const buffer = Reflect.apply(factory,receiver,values);
              assert.equal(Object.getPrototypeOf(buffer),ctx.ArrayBuffer.prototype,path);
              assert.equal(buffer.byteLength,8*C.BYTES_PER_ELEMENT,path);
              if (ctx.ArrayBuffer.prototype.resize) {
                assert.equal(buffer.resizable,row.name !== "bound makeArrayBuffer",path);
              }
              s.buffer = buffer;
              s.phase = "created";
              return buffer;
            }
          });
          const ctor = new Proxy(C,{
            construct(target,values) {
              assert.equal(s.phase,"created",path);
              assert.equal(values.length,3,path);
              assert.equal(values[0],s.buffer,path);
              assert.equal(values[1],0,path);
              assert.equal(values[2],1,path);
              const view = Reflect.construct(target,values,target);
              assert.equal(view.buffer,s.buffer,path);
              assert.equal(view.length,1,path);
              s.view = view;
              s.phase = "initialized";
              return view;
            }
          });
          const out = Reflect.apply(body,that,[ctor,make]);
          assert.equal(s.phase,"checked",path);
          s = undefined;
          return out;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(assertion,undefined,path);
    assert.deepEqual([entries,called,visits],[size,detach ? 1 : 0,roster.length],path);
  };
}
