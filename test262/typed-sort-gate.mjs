import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const paths = new Map([
  ["test/built-ins/TypedArray/prototype/sort/BigInt/comparefn-nonfunction-call-throws.js","big"],
  ["test/built-ins/TypedArray/prototype/sort/comparefn-nonfunction-call-throws.js","number"],
  ["test/built-ins/TypedArray/prototype/toSorted/comparefn-not-a-function.js","invalid"],
  ["test/built-ins/TypedArray/prototype/toSorted/comparefn-stop-after-error.js","stop"],
]);

export function typedSortGateProfile(path) {
  if (paths.has(path)) return "typedSortGate";
}

export function typedSortGateMetadata(row,profile) {
  assert.ok(profile === "typedSortGate" && paths.has(row.path),row.path);
  const variant = paths.get(row.path);
  const features = variant === "big" ? ["BigInt","TypedArray"] :
    variant === "number" ? ["TypedArray"] : ["TypedArray","change-array-by-copy"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js"],
      ["assert.js","sta.js","testTypedArray.js"]],row.path);
}

export function typedSortGatePlan(row,source,harness,profile) {
  typedSortGateMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,paths.get(row.path));
}

function checkCandidate(ctx,value,i,path) {
  if (i === 4) {
    assert.equal(Object.getPrototypeOf(value),ctx.RegExp.prototype,path);
    assert.ok(value.global && !value.ignoreCase && !value.sticky && !value.multiline &&
      !value.unicode && !value.dotAll && !value.hasIndices && !value.unicodeSets,path);
    // RegExp.prototype.source is implementation-defined. No spelling test.
  } else if (i === 7) {
    assert.ok(Array.isArray(value) && value.length === 0,path);
  } else if (i === 8) {
    assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(value),[],path);
  } else if (i === 9) {
    assert.equal(typeof value,"symbol",path);
    assert.equal(value.description,undefined,path);
  } else {
    assert.equal(value,[null,true,false,"",null,42,42n][i],path);
  }
}

function observe(ctx,path,variant) {
  const big = variant === "big";
  const copy = variant === "invalid" || variant === "stop";
  const stop = variant === "stop";
  const roster = factoryRoster(ctx,big,false,!copy);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const input = copy ? (stop ? [3,1,2] : [1]) : [42,43,44,45,46].map(n => big ? BigInt(n) : n);
  const total = copy ? (stop ? 1 : 10) : 8;
  const method = copy ? "toSorted" : "sort";
  const proto = ctx.TypedArray.prototype;
  let visits = 0, helpers = 0, s;
  const receivers = new WeakSet();

  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      assert.equal(s.phase,stop ? "built" : "inside",path);
      const invocation = s.invokes++;
      assert.ok(invocation < total,path);
      if (invocation === 0) {
        assert.ok(!receivers.has(self),path);
        receivers.add(self);
        s.self = self;
      }
      assert.equal(self,s.self,path);
      assert.equal(Object.getPrototypeOf(self),s.C.prototype,path);
      assert.deepEqual(Array.from(self),input,path);
      assert.equal(args.length,1,path);
      if (stop) {
        const compare = new Proxy(args[0],{
          apply(original,receiver,pair) {
            ++s.comparisons;
            assert.equal(receiver,undefined,path);
            assert.equal(pair.length,2,path);
            assert.ok(pair.every(x => input.includes(x)),path);
            try {
              return Reflect.apply(original,receiver,pair);
            } catch (error) {
              assert.equal(error.constructor,ctx.Test262Error,path);
              s.cause = error;
              throw error;
            }
          }
        });
        try {
          const result = Reflect.apply(fn,self,[compare]);
          assert.equal(s.comparisons,0,path);
          assert.equal(Object.getPrototypeOf(result),s.C.prototype,path);
          assert.notEqual(result.buffer,self.buffer,path);
          assert.equal(result.length,self.length,path);
          s.phase = "returned";
          return result;
        } catch (error) {
          assert.equal(error,s.cause,path);
          assert.equal(s.comparisons,1,path);
          s.phase = "threw";
          throw error;
        }
      }
      const value = args[0];
      const index = !copy && invocation >= 6 ? invocation + 1 : invocation;
      checkCandidate(ctx,value,index,path);
      if (copy) {
        assert.equal(value,ctx.invalidComparators[invocation],path);
        assert.equal(typeof s.message,"string",path);
        if (index !== 4) assert.equal(s.message,String(value),path);
      }
      try {
        Reflect.apply(fn,self,args);
      } catch (error) {
        assert.equal(error.constructor,ctx.TypeError,path);
        assert.deepEqual(Array.from(self),input,path);
        s.phase = "refused";
        throw error;
      }
      assert.fail("non-callable comparator accepted");
    }
  });

  if (!stop) {
    ctx.assert.throws = new Proxy(ctx.assert.throws,{
      apply(fn,self,args) {
        assert.equal(s.phase,"built",path);
        assert.equal(args.length,copy ? 3 : 2,path);
        assert.equal(args[0],ctx.TypeError,path);
        s.message = args[2];
        s.phase = "inside";
        const result = Reflect.apply(fn,self,args);
        assert.equal(s.phase,"refused",path);
        s.phase = "built";
        return result;
      }
    });
  } else {
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
      apply(fn,self,args) {
        assert.ok(s.phase === "returned" || s.phase === "threw",path);
        assert.deepEqual(Array.from(args).slice(0,2),[true,true],path);
        assert.ok(s.comparisons <= 1,path);
        assert.deepEqual(Array.from(s.self),input,path);
        const result = Reflect.apply(fn,self,args);
        s.phase = "built";
        return result;
      }
    });
  }

  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(++helpers,1,path);
      assert.equal(args.length,copy ? 1 : 4,path);
      if (!copy) {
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
          s = {C:row.ctor,phase:"begin",invokes:0,comparisons:0};
          const make = new Proxy(pair[1],{
            apply(factory,receiver,values) {
              assert.equal(s.phase,"begin",path);
              assert.equal(values.length,1,path);
              assert.ok(Array.isArray(values[0]),path);
              assert.deepEqual(Array.from(values[0]),input,path);
              const value = Reflect.apply(factory,receiver,values);
              s.phase = "built";
              return value;
            }
          });
          const result = Reflect.apply(body,that,[row.ctor,make]);
          assert.equal(s.phase,"built",path);
          assert.equal(s.invokes,total,path);
          s = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([helpers,visits],[1,roster.length],path);
  };
}
