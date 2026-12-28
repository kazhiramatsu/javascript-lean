import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);
const detachDigest = "d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e";
export const detaches = profile => profile === "typedCallbackDetach" || profile === "typedPredicateDetach";
export const callbackKind = profile => profile.startsWith("typedCallback") || profile === "typedPredicateDetach";

const prefix = /^test\/built-ins\/TypedArray\/prototype\/(every|filter|find(?:Last)?(?:Index)?|forEach|map|reduce(?:Right)?|some)\/(BigInt\/)?([^/]+)\.js$/;
const ordinary = /^(?:callbackfn-(?:arguments-(?:with(?:out)?-thisarg|(?:custom|default)-accumulator)|not-called-on-empty|return-does-not-change-instance|returns-abrupt|this)|predicate-not-called-on-empty-array|return-abrupt-from-predicate-call|empty-instance-(?:return-initialvalue|with-no-initialvalue-throws)|return-first-value-without-callbackfn)$/;

export function callbackProfile(path) {
  const [,method,,name] = prefix.exec(path) ?? [];
  if (name === "callbackfn-detachbuffer" && !["filter","find","findIndex","findLast","findLastIndex"].includes(method))
    return "typedCallbackDetach";
  if (name === "predicate-may-detach-buffer" && method.startsWith("find")) return "typedPredicateDetach";
  if (!method?.startsWith("find") && (name === "values-are-not-cached" ||
      /^callbackfn-set-value-during-(?:interaction|iteration)$/.test(name))) return "typedCallbackChange";
  if (name === "arraylength-internal" && ["forEach","map"].includes(method)) return "typedCallbackCount";
  if (["get-length-uses-internal-arraylength","get-length-ignores-length-prop","arraylength-internal"].includes(name))
    return "typedCallbackLength";
  if (["callbackfn-not-callable-throws","callbackfn-is-not-callable","callbackfn-is-not-callable-throws",
    "predicate-is-not-callable-throws"].includes(name)) return "typedCallbackGate";
  if (name === "predicate-call-parameters" ||
      /^callbackfn-no-(interaction|iteration)-over-non-integer(-properties)?$/.test(name)) return "typedCallbackExtra";
  if (name === "predicate-call-this-strict") return "typedCallbackThisStrict";
  if (name === "predicate-call-this-non-strict") return "typedCallbackThisSloppy";
  if (name && ordinary.test(name)) return "typedCallback";
}

export function callbackMetadata(row,profile) {
  const path = row.path;
  assert.ok(profile && profile === callbackProfile(path),path);
  const [,method,group] = prefix.exec(path);
  const strict = profile === "typedCallbackThisStrict", sloppy = profile === "typedCallbackThisSloppy";
  const flags = strict ? ["onlyStrict"] : sloppy ? ["noStrict"] : [];
  const modes = strict ? ["strict"] : sloppy ? ["sloppy"] : ["sloppy","strict"];
  const symbol = profile === "typedCallbackExtra" ? !method.startsWith("find") :
    profile === "typedCallbackGate" && ["every","filter","some","reduce","reduceRight"].includes(method);
  const features = [...(group ? ["BigInt"] : []),
    ...(symbol ? ["Symbol"] : []),
    ...(profile === "typedCallbackChange" && path.includes("/callbackfn-set-") ? ["Reflect.set"] : []),
    "TypedArray",...(method.startsWith("findLast") ? ["array-find-from-last"] : [])];
  const includes = profile === "typedPredicateDetach" ? ["testTypedArray.js","detachArrayBuffer.js"]
    : profile === "typedCallbackDetach" ? ["detachArrayBuffer.js","testTypedArray.js"] : ["testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,flags,modes,features,includes,["assert.js","sta.js",...includes]],path);
}

// Check the exact realm capabilities covered by the Lean traversal. Earlier
// scripts receive an ordinary uninstrumented run in a separate realm.
export function factoryRoster(ctx,big,onlyPassthrough = false,excludeImmutable = false) {
  const proto = ctx.ArrayBuffer.prototype;
  assert.ok(onlyPassthrough || excludeImmutable || !proto.transferToImmutable,"unmodeled immutable TypedArray factory");
  const names = ["makePassthrough","makeArray","makeArrayLike",
    ...(ctx.Symbol.iterator ? ["makeIterable"] : []),"makeArrayBuffer",
    ...(proto.resize ? ["makeResizableArrayBuffer","makeGrownArrayBuffer","makeShrunkArrayBuffer"] : [])];
  const ctors = big ? ["BigInt64Array","BigUint64Array"] :
    ["Float64Array","Float32Array",...(ctx.Float16Array ? ["Float16Array"] : []),
     "Int32Array","Int16Array","Int8Array","Uint32Array","Uint16Array","Uint8Array","Uint8ClampedArray"];
  if (onlyPassthrough) {
    assert.equal(Array.from(ctx.typedArrayCtorArgFactories).filter(f => f === ctx.makePassthrough).length,1);
    names.length = 1;
  } else {
    const roster = names.map(name => ctx[name]);
    if (excludeImmutable && ctx.makeImmutableArrayBuffer) roster.push(ctx.makeImmutableArrayBuffer);
    assert.deepEqual(Array.from(ctx.typedArrayCtorArgFactories),roster);
  }
  assert.deepEqual(Array.from(big ? ctx.bigIntArrayConstructors : ctx.typedArrayConstructors),
    ctors.map(name => ctx[name]));
  return names.flatMap(name => ctors.map(ctor => ({ctor:ctx[ctor],name:"bound "+name})));
}

// The reference vector is independent of subsequent engine reads. Check every
// mutation before the method advances, including the second write to index 0
// (or 2 for reduceRight), and the distinct map/filter destination.
function writes(method,path,self,before,reverse) {
  const rewriteCurrent = path.includes("/callbackfn-set-");
  const convert = path.includes("/BigInt/") ? BigInt : Number;
  const expected = [42,43,44].map(convert);
  if (reverse && !rewriteCurrent) expected.reverse();
  assert.deepEqual(before,expected,path);
  let visits = 0;
  return {
    read(i) {
      assert.equal(self[i],expected[i],path);
      return expected[i];
    },
    step(i) {
      const first = reverse ? 2 : 0;
      if (rewriteCurrent) {
        if (visits) expected[first] = convert(7);
        expected[i] = convert(visits);
      } else if (visits < 2) {
        expected[i + (reverse ? -1 : 1)] = convert(42);
      }
      visits++;
      assert.deepEqual(Array.from(self),expected,path);
    },
    finish(out) {
      assert.equal(visits,3,path);
      assert.deepEqual(Array.from(self),expected,path);
      if (method === "map" || method === "filter") {
        assert.notEqual(out,self,path);
        assert.notEqual(out.buffer,self.buffer,path);
        assert.equal(Object.getPrototypeOf(out),Object.getPrototypeOf(self),path);
        assert.deepEqual(Array.from(out),method === "map" ? [0,0,0].map(convert) : [],path);
      }
    },
  };
}

// Detach on the first callback. A suspended iteration retains its original
// bound. Integer-indexed reads on the now detached view yield undefined.
function detachment(method,path,self,before) {
  const convert = path.includes("/BigInt/") ? BigInt : Number;
  const buffer = self.buffer;
  assert.deepEqual(before,[convert(0),convert(0)],path);
  assert.equal(buffer.detached,false,path);
  let visits = 0;
  return {
    read(i) {
      const expected = visits === 0 ? convert(0) : undefined;
      assert.equal(self[i],expected,path);
      return expected;
    },
    step() {
      assert.equal(buffer.detached,true,path);
      assert.equal(self.length,0,path);
      visits++;
    },
    finish(out) {
      assert.equal(visits,2,path);
      if (method === "map") {
        assert.notEqual(out.buffer,buffer,path);
        assert.deepEqual(Array.from(out),[convert(1),convert(1)],path);
      }
      if (method === "findIndex" || method === "findLastIndex") assert.equal(out,-1,path);
      if (method === "find" || method === "findLast") assert.equal(out,undefined,path);
    },
  };
}

function traceMethod(ctx,method,path,gate,visit,profile) {
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const length = Object.getOwnPropertyDescriptor(proto,"length").get;
  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      const group = visit();
      assert.equal(Object.getPrototypeOf(self),group.ctor.prototype,path);
      assert.equal(group.allocations,group.receivers.length + (group.receiver === undefined ? 1 : 0),path);
      if (group.receiver === undefined) {
        assert.ok(!group.receivers.includes(self),path);
        group.receiver = self;
        group.receivers.push(self);
      } else assert.equal(group.receiver,self,path);
      group.methods++;
      if (gate) {
        assert.notEqual(typeof args[0],"function",path);
        try { Reflect.apply(fn,self,args); }
        catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          group.rejections++;
          throw error;
        }
        assert.fail(path);
      }
      const n = Reflect.apply(length,self,[]);
      const values = Array.from(self);
      const reduce = method.startsWith("reduce");
      const reverse = method === "reduceRight" || method.startsWith("findLast");
      const change = profile === "typedCallbackChange" ? writes(method,path,self,values,reverse)
        : detaches(profile) ? detachment(method,path,self,values) : null;
      const delta = reverse ? -1 : 1;
      let i = reverse ? n-1 : 0;
      let accumulator = args[1], done = false;
      if (reduce && args.length < 2) {
        accumulator = values[i];
        i += delta;
      }
      const callback = new Proxy(args[0],{
        apply(cb,receiver,params) {
          assert.ok(!done && i >= 0 && i < n,path);
          assert.equal(receiver,reduce ? undefined : args[1],path);
          assert.equal(params.length,reduce ? 4 : 3,path);
          if (reduce) assert.equal(params[0],accumulator,path);
          assert.equal(params.at(-3),change ? change.read(i) : values[i],path);
          assert.equal(params.at(-2),i,path);
          assert.equal(params.at(-1),self,path);
          const result = Reflect.apply(cb,receiver,params);
          change?.step(i);
          if (reduce) accumulator = result;
          if (method === "every") done = !result;
          if (method === "some" || method.startsWith("find")) done = !!result;
          i += delta;
          return result;
        },
      });
      const result = Reflect.apply(fn,self,[callback,...args.slice(1)]);
      assert.ok(done || i < 0 || i >= n,path);
      if (reduce) assert.equal(result,accumulator,path);
      if (change) change.finish(result);
      else assert.deepEqual(Array.from(self),values,path);
      return result;
    },
  });
}

export function typedCallbackPlan(row,source,harness,profile) {
  const {path} = row;
  callbackMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,hash] of helpers) assert.equal(sha256(harness.get(name)),hash,name);
  const [,method,group] = prefix.exec(path);
  const gate = profile === "typedCallbackGate";
  const onlyPassthrough = profile === "typedCallbackLength";
  const excludeImmutable = profile === "typedCallbackChange" || detaches(profile);
  if (detaches(profile)) assert.equal(sha256(harness.get("detachArrayBuffer.js")),detachDigest,path);
  const allocations = profile === "typedCallbackCount" ? 2 : 1;
  return ctx => {
    const roster = factoryRoster(ctx,!!group,onlyPassthrough,excludeImmutable);
    const key = group ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
    let calls = 0, count = 0, active;
    traceMethod(ctx,method,path,gate,() => active,profile);
    ctx[key] = new Proxy(ctx[key],{
      apply(fn,receiver,args) {
        assert.equal(args.length,onlyPassthrough ? 3 : excludeImmutable ? 4 : 1,path);
        if (onlyPassthrough) {
          assert.equal(args[1],null,path);
          assert.deepEqual(Array.from(args[2]),["passthrough"],path);
        }
        if (excludeImmutable) {
          assert.equal(args[1],null,path);
          assert.equal(args[2],null,path);
          assert.deepEqual(Array.from(args[3]),["immutable"],path);
        }
        assert.equal(calls++,0,path);
        const visit = new Proxy(args[0],{
          apply(body,self,pair) {
            assert.equal(pair.length,2,path);
            const [ctor,bound] = pair;
            const entry = roster[count++];
            assert.equal(entry.ctor,ctor,path);
            assert.equal(bound.name,entry.name,path);
            active = {ctor,allocations:0,methods:0,rejections:0,receivers:[]};
            const factory = new Proxy(bound,{
              apply(make,that,inputs) {
                assert.equal(inputs.length,1,path);
                active.receiver = undefined;
                active.allocations++;
                return Reflect.apply(make,that,inputs);
              },
            });
            const out = Reflect.apply(body,self,[ctor,factory]);
            assert.equal(active.allocations,allocations,path);
            assert.equal(active.receivers.length,allocations,path);
            assert.ok(active.methods > 0,path);
            if (gate) assert.equal(active.rejections,active.methods,path);
            active = undefined;
            return out;
          },
        });
        return Reflect.apply(fn,receiver,[visit,...args.slice(1)]);
      },
    });
    return result => {
      assert.equal(result,undefined,path);
      assert.equal(calls,1,path);
      assert.equal(count,roster.length,path);
      assert.equal(active,undefined,path);
      if (detaches(profile)) return roster.length;
    };
  };
}
