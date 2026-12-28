import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const paths = /^test\/built-ins\/TypedArrayConstructors\/ctors(-bigint)?\/(buffer-arg|length-arg|no-args|object-arg|typedarray-arg)\/([^/]+)\.js$/;
const fail = "custom-proto-access-throws";
const plain = "use-custom-proto-if-object";
const local = "use-default-proto-if-custom-proto-is-not-object";
const foreign = "proto-from-ctor-realm";

export function typedCtorProfile(path) {
  const [,big,input,label] = paths.exec(path) ?? [];
  if (!label || (label.endsWith("-sab") && input !== "buffer-arg")) return;
  const kind = label.replace(/-sab$/,"");
  if (kind === foreign) return "typedCtorRealm";
  if (kind === fail) return "typedCtorProto";
  if ((kind === plain || kind === local) && !(big && input === "typedarray-arg")) return "typedCtorProto";
}

export function typedCtorMetadata(row,profile) {
  const path = row.path;
  assert.ok(profile,path);
  assert.equal(typedCtorProfile(path),profile,path);
  const [,big,,label] = paths.exec(path);
  const kind = label.replace(/-sab$/,"");
  const shared = label.endsWith("-sab") ? ["SharedArrayBuffer"] : [];
  const features = [...(big ? ["BigInt"] : []),...(kind === foreign ? ["cross-realm"] : []),
    ...(kind === fail ? [] : shared),...(kind !== local ? ["Reflect"] : []),
    ...(kind === fail ? shared : []),"TypedArray"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js"],[...helpers.keys()]],path);
}

function inputLength(ctx,path,input,kind,list,C,big) {
  assert.equal(Object.getPrototypeOf(list),ctx.Array.prototype,path);
  // Both "object-arg" custom-prototype cases actually pass an empty list.
  if (input === "no-args" || (input === "object-arg" && kind === plain)) {
    assert.equal(list.length,0,path);
    return 0;
  }
  assert.equal(list.length,1,path);
  const value = list[0];
  if (input === "length-arg") {
    assert.equal(value,kind === foreign ? 0 : 1,path);
    return value;
  }
  if (input === "buffer-arg") {
    if (kind !== foreign) assert.equal(value,ctx.buffer,path);
    const shared = path.endsWith("-sab.js");
    const B = shared ? ctx.SharedArrayBuffer : ctx.ArrayBuffer;
    assert.equal(Object.getPrototypeOf(value),B.prototype,path);
    assert.equal(value[shared ? "growable" : "resizable"],false,path);
    assert.equal(value.byteLength,8,path);
    return 8/C.BYTES_PER_ELEMENT;
  }
  if (input === "object-arg") {
    if (kind !== foreign) assert.equal(value,ctx.o,path);
    assert.equal(Object.getPrototypeOf(value),(kind === local ? ctx.Array : ctx.Object).prototype,path);
    assert.deepEqual(Reflect.ownKeys(value),kind === local ? ["length"] : [],path);
    if (kind === local) assert.equal(value.length,0,path);
    return 0;
  }
  assert.equal(input,"typedarray-arg",path);
  const base = kind === foreign ? C : big ? ctx.BigInt64Array : ctx.Int8Array;
  if (kind !== foreign) assert.equal(value,ctx.sample,path);
  assert.equal(Object.getPrototypeOf(value),base.prototype,path);
  assert.equal(value.length,kind === fail || kind === foreign ? 0 : 8,path);
  return value.length;
}

// A proxy over a descriptor getter preserves its receiver, return and thrown
// identity. Do not let a host assertion masquerade as a Test262Error.
function observeAccessor(ctx,path,current) {
  let installed = 0;
  ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
    apply(fn,that,args) {
      if (args[0] !== ctx.newTarget || args[1] !== "prototype") return Reflect.apply(fn,that,args);
      assert.equal(installed++,0,path);
      assert.equal(args.length,3,path);
      assert.equal(Object.hasOwn(ctx.newTarget,"prototype"),false,path);
      const get = new Proxy(args[2].get,{
        apply(hook,receiver,params) {
          const event = {receiver,params};
          current().gets.push(event);
          try {
            return Reflect.apply(hook,receiver,params);
          } catch (error) {
            event.error = error;
            throw error;
          }
        }
      });
      return Reflect.apply(fn,that,[ctx.newTarget,"prototype",{get}]);
    }
  });
  return () => assert.equal(installed,1,path);
}

function observeConstruction(ctx,path,input,kind,big,current) {
  const receivers = new Set(), buffers = new Set(), errors = new Set();
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const read = (o,key) => Reflect.apply(Object.getOwnPropertyDescriptor(proto,key).get,o,[]);
  const getterCheck = kind === fail ? observeAccessor(ctx,path,current) : null;
  ctx.Reflect.construct = new Proxy(ctx.Reflect.construct,{
    apply(fn,that,args) {
      const visit = current();
      assert.equal(visit.calls++,0,path);
      assert.equal(that,ctx.Reflect,path);
      assert.equal(args.length,3,path);
      const [C,list,target] = args;
      assert.equal(C,visit.ctor,path);
      const length = inputLength(ctx,path,input,kind,list,C,big);
      assert.equal(target,kind === foreign ? ctx.C : ctx.newTarget,path);
      const realm = kind === foreign ? ctx.other : ctx;
      assert.equal(Object.getPrototypeOf(target),realm.Function.prototype,path);
      if (kind === foreign) {
        assert.notEqual(realm.Function,ctx.Function,path);
        assert.notEqual(realm[C.name].prototype,C.prototype,path);
      }
      if (kind === fail) {
        const descriptor = Object.getOwnPropertyDescriptor(target,"prototype");
        assert.equal(typeof descriptor.get,"function",path);
        assert.deepEqual([descriptor.enumerable,descriptor.configurable,descriptor.set],[false,false,undefined],path);
        try {
          Reflect.apply(fn,that,args);
          assert.fail(path);
        } catch (error) {
          assert.equal(visit.gets.length,1,path);
          const [event] = visit.gets;
          assert.equal(event.receiver,target,path);
          assert.equal(event.params.length,0,path);
          assert.equal(event.error,error,path);
          assert.equal(error.constructor,ctx.Test262Error,path);
          assert.ok(!errors.has(error),path);
          errors.add(error);
          throw error;
        }
      }
      assert.equal(target.prototype,kind === plain ? ctx.proto : null,path);
      const result = Reflect.apply(fn,that,args);
      assert.equal(Object.getPrototypeOf(result),kind === plain ? ctx.proto : realm[C.name].prototype,path);
      assert.equal(result.constructor,kind === plain ? ctx.Object : realm[C.name],path);
      assert.ok(!receivers.has(result) && Object.isExtensible(result),path);
      receivers.add(result);
      assert.equal(read(result,ctx.Symbol.toStringTag),C.name,path);
      assert.equal(read(result,"byteOffset"),0,path);
      assert.equal(read(result,"length"),length,path);
      assert.equal(read(result,"byteLength"),length*C.BYTES_PER_ELEMENT,path);
      const buffer = read(result,"buffer");
      if (input === "buffer-arg") assert.equal(buffer,list[0],path);
      else {
        if (input === "typedarray-arg") assert.notEqual(buffer,list[0].buffer,path);
        assert.ok(!buffers.has(buffer),path);
        buffers.add(buffer);
      }
      for (let i=0; i<length; i++) assert.equal(result[i],big ? 0n : 0,path);
      return result;
    }
  });
  return () => getterCheck?.();
}

// Install after the harness and after the optional factoryHost(ctx,1).
// The caller also checks the host count when execution is complete.
export function typedCtorPlan(row,source,harness,profile) {
  typedCtorMetadata(row,profile);
  const path = row.path;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const [,group,input,label] = paths.exec(path);
  const kind = label.replace(/-sab$/,"");
  const big = !!group;
  return ctx => {
    if (kind === foreign) assert.equal(typeof ctx.$262?.createRealm,"function",path);
    const roster = factoryRoster(ctx,big,true);
    const key = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
    let calls = 0, visits = 0, active;
    const finish = observeConstruction(ctx,path,input,kind,big,() => active);
    ctx[key] = new Proxy(ctx[key],{
      apply(fn,that,args) {
        assert.equal(calls++,0,path);
        assert.equal(args.length,3,path);
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
        const visit = new Proxy(args[0],{
          apply(body,self,pair) {
            const {ctor,name} = roster[visits++];
            assert.equal(pair.length,2,path);
            assert.equal(pair[0],ctor,path);
            assert.equal(pair[1].name,name,path);
            active = {ctor,calls:0,gets:[]};
            const out = Reflect.apply(body,self,pair);
            assert.equal(active.calls,1,path);
            assert.equal(active.gets.length,kind === fail ? 1 : 0,path);
            active = undefined;
            return out;
          }
        });
        return Reflect.apply(fn,that,[visit,...args.slice(1)]);
      }
    });
    return () => {
      finish();
      assert.deepEqual([calls,visits],[1,roster.length],path);
    };
  };
}
