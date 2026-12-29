import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const prefix = "test/built-ins/TypedArray/prototype/with/";
const table = new Map([
  ["negative-index-resize-to-in-bounds",["Resize",[],4,4,-1,123]],
  ["negative-index-resize-to-out-of-bounds",["Resize",[0,0,0,0],4,1,-1,123]],
  ["BigInt/negative-index-resize-to-out-of-bounds",["Resize",[0n,0n],2,1,-1,0n]],
  ["valid-typedarray-index-checked-after-coercions",["Resize",[],1,1,0,0]],
  ["index-validated-against-current-length",["Extend",[11,22],5,5,4,123]],
  ["index-coercion-shrinks",["Shrink",[1,2,3],3,1,0,9,true]],
  ["value-coercion-shrinks",["Shrink",[1,2,3],3,1,0,9]],
  ["BigInt/index-coercion-shrinks",["DraftShrink",[1n,2n,3n],3,1,0,9n,true]],
  ["BigInt/value-coercion-shrinks",["DraftShrink",[1n,2n,3n],3,1,0,9n]],
]);


const negative = new Map([
  [prefix + "BigInt/negative-index-resize-to-out-of-bounds.js",
    "018266cacdd37d6377a0dfb00eee6f171841a0e0774669511ae3fb1a6f177109"],
  [prefix + "negative-index-resize-to-in-bounds.js",
    "57dd8a729e557594ca71d883b447697bddd649080e491d349be285b672a95144"],
  [prefix + "negative-index-resize-to-out-of-bounds.js",
    "db3d0171a06ec8c98c3deb85ab8cd40df036b691ceb19c330b35ae477186ed9e"],
]);

export const withResizePaths = Object.freeze([...negative.keys()]);
export const withResizeDifference = path => negative.has(path);

export function validateWithResizeDifference(row,profile) {
  assert.equal(profile,"typedWithResize",row.path);
  assert.ok(withResizeDifference(row.path),row.path);
  assert.equal(row.sha256,negative.get(row.path),row.path);
  typedWithResizeMetadata(row,profile);
}

const innerMessage = "Cannot convert undefined to a BigInt";
function expectedFailure(big) {
  const reason = big ? "Expected a RangeError but got a TypeError" :
    "Expected a RangeError to be thrown but no exception was thrown at all";
  const first = big ? "BigInt64Array" : "Float64Array";
  return {first,reason,message:reason + " (Testing with " + first + " and makePassthrough.)"};
}

function errorOf(error,ctor,message,path) {
  assert.ok(error && error instanceof ctor,path);
  assert.equal(Object.getPrototypeOf(error),ctor.prototype,path);
  assert.equal(error.constructor,ctor,path);
  assert.equal(error.message,message,path);
}

function makeRealm(row,harness) {
  const ctx = scriptContext();
  for (const name of row.harness) {
    const body = harness.get(name);
    assert.equal(sha256(body),helpers.get(name),name);
    new Script(body,{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

// A single failed assertion terminates the helper at the first constructor.
// Keep the original abrupt completion independent of the tracing realm.
export function observeWithResizeDifference({row,source,profile},harness) {
  validateWithResizeDifference(row,profile);
  const path = row.path;
  assert.equal(sha256(source),row.sha256,path);
  const failure = expectedFailure(path.includes("/BigInt/"));
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(text,{filename:path});
    function failureIn(ctx) {
      try {
        script.runInContext(ctx,{timeout:1000});
      } catch (error) {
        errorOf(error,ctx.Test262Error,failure.message,path);
        return error;
      }
      assert.fail("Review the negative-index resize disagreement for "+path+" ("+mode+")");
    }
    const plain = makeRealm(row,harness);
    const original = failureIn(plain);
    const traced = makeRealm(row,harness);
    assert.notEqual(plain.Test262Error,traced.Test262Error,path);
    const finish = observe(traced,path,schedule(path),failure);
    const second = failureIn(traced);
    assert.equal(second.message,original.message,path);
    finish(second);
  }
  return row.modes.length;
}

function schedule(path) {
  if (!path.startsWith(prefix) || !path.endsWith(".js")) return;
  return table.get(path.slice(prefix.length,-3));
}

export function typedWithResizeProfile(path) {
  const plan = schedule(path);
  return plan && "typedWith"+plan[0];
}

export function typedWithResizeMetadata(row,profile) {
  assert.ok(profile && profile === typedWithResizeProfile(row.path),row.path);
  const extra = row.path.includes("/BigInt/") ? ["BigInt"] : [];
  const solo = profile === "typedWithExtend";
  const includes = solo ? [] : profile === "typedWithShrink"
    ? ["testTypedArray.js","compareArray.js"] : ["testTypedArray.js"];
  const features = solo ? ["TypedArray","resizable-arraybuffer"]
    : [...extra,"TypedArray","change-array-by-copy","resizable-arraybuffer"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedWithResizePlan(row,source,harness,profile) {
  typedWithResizeMetadata(row,profile);
  assert.ok(!withResizeDifference(row.path),row.path);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,schedule(row.path));
}

function observe(ctx,path,[area,before,limit,next,i,v,inIndex = false],failure) {
  const solo = area === "Extend", big = typeof v === "bigint";
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = solo ? [] : factoryRoster(ctx,big,true);
  const after = Array.from({length:next},(_,j) => before[j] ?? (big ? 0n : 0));
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const buf = ctx.ArrayBuffer.prototype;
  let calls = 0, cursor = 0;
  function begin(ctor) {
    return {ctor, width:ctor.BYTES_PER_ELEMENT, stage:0, classifier:0};
  }
  let active = solo ? begin(ctx.Int8Array) : undefined;
  function checkSource(expected) {
    const {input,buffer,width} = active;
    assert.equal(input.buffer,buffer,path);
    assert.equal(buffer.resizable,true,path);
    assert.equal(buffer.maxByteLength,limit*width,path);
    assert.equal(buffer.byteLength,expected.length*width,path);
    assert.equal(input.byteOffset,0,path);
    assert.equal(input.byteLength,expected.length*width,path);
    assert.deepEqual(Array.from(input),expected,path);
  }
  function finish() {
    assert.equal(active.stage,5,path);
    assert.equal(active.classifier,area === "Shrink" ? 1 : 0,path);
    checkSource(after);
  }

  if (failure) {
    // Distinguish the callback's inner throw from the outer assertion error.
    ctx.assert.throws = new Proxy(ctx.assert.throws,{
      apply(fn,self,args) {
        assert.equal(active?.stage,0,path);
        assert.equal(active.asserting,undefined,path);
        assert.equal(cursor,1,path);
        assert.equal(active.ctor.name,failure.first,path);
        assert.equal(active.width,8,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],ctx.RangeError,path);
        active.asserting = true;
        args[1] = new Proxy(args[1],{
          apply(body,that,argv) {
            assert.equal(active.stage,0,path);
            assert.equal(argv.length,0,path);
            try {
              const answer = Reflect.apply(body,that,argv);
              assert.equal(answer,undefined,path);
              assert.ok(!big && active.returned,path);
              return answer;
            } catch (error) {
              assert.ok(big && error === active.inner,path);
              throw error;
            } finally {
              assert.equal(active.stage,5,path);
              active.exited = true;
            }
          }
        });
        try {
          Reflect.apply(fn,self,args);
        } catch (error) {
          assert.equal(active.exited,true,path);
          errorOf(error,ctx.Test262Error,failure.reason,path);
          active.failure = error;
          throw error;
        }
        assert.fail(path);
      }
    });
  }
  buf.resize = new Proxy(buf.resize,{
    apply(fn,self,args) {
      assert.equal(active?.stage,2,path);
      assert.equal(self,active.buffer,path);
      assert.deepEqual(Array.from(args),[next*active.width],path);
      checkSource(before);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      checkSource(after);
      active.stage = 3;
      return result;
    }
  });
  proto.with = new Proxy(proto.with,{
    apply(fn,self,args) {
      assert.equal(active?.stage,0,path);
      if (failure) assert.equal(active.asserting,true,path);
      assert.equal(Object.getPrototypeOf(self),active.ctor.prototype,path);
      active.input = self;
      active.buffer = self.buffer;
      checkSource(before);
      active.stage = 1;
      assert.equal(args.length,2,path);
      assert.equal(args[inIndex ? 1 : 0],inIndex ? v : i,path);
      const value = args[inIndex ? 0 : 1];
      value.valueOf = new Proxy(value.valueOf,{
        apply(method,receiver,argv) {
          assert.equal(active.stage,1,path);
          assert.equal(value,receiver,path);
          assert.equal(argv.length,0,path);
          active.stage = 2;
          const x = Reflect.apply(method,receiver,argv);
          assert.equal(active.stage,3,path);
          assert.equal(x,inIndex ? i : v,path);
          checkSource(after);
          active.stage = 4;
          return x;
        }
      });
      const throws = failure ? (big ? ctx.TypeError : null)
        : i < 0 ? ctx.RangeError : area === "DraftShrink" ? ctx.TypeError : null;
      if (throws) {
        try {
          Reflect.apply(fn,self,args);
        } catch (error) {
          assert.equal(active.stage,4,path);
          assert.equal(Object.getPrototypeOf(error),throws.prototype,path);
          if (failure) {
            errorOf(error,ctx.TypeError,innerMessage,path);
            active.inner = error;
          }
          checkSource(after);
          active.stage = 5;
          throw error;
        }
        assert.fail(path);
      }
      const out = Reflect.apply(fn,self,args);
      assert.equal(active.stage,4,path);
      checkSource(after);
      assert.notEqual(out,self,path);
      assert.notEqual(out.buffer,self.buffer,path);
      assert.equal(out.buffer.resizable,false,path);
      assert.equal(out.buffer.byteLength,before.length*active.width,path);
      assert.equal(out.byteOffset,0,path);
      assert.equal(Object.getPrototypeOf(out),active.ctor.prototype,path);
      const fill = active.ctor.name.startsWith("Float") ? NaN : 0;
      const expected = failure ? (before.length ? [123,NaN,NaN,NaN] : [])
        : before.map((_,j) => j === i ? v : after[j] ?? fill);
      assert.deepEqual(Array.from(out),expected,path);
      active.returned = true;
      active.stage = 5;
      return out;
    }
  });
  if (area === "Shrink") {
    ctx.isFloatTypedArrayConstructor = new Proxy(ctx.isFloatTypedArrayConstructor,{
      apply(fn,self,args) {
        assert.equal(active?.stage,5,path);
        assert.equal(++active.classifier,1,path);
        assert.deepEqual(Array.from(args),[active.ctor],path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,active.ctor.name.startsWith("Float"),path);
        return result;
      }
    });
  }
  if (!solo) {
    ctx[helper] = new Proxy(ctx[helper],{
      apply(fn,self,args) {
        assert.equal(++calls,1,path);
        assert.equal(args.length,3,path);
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
        args[0] = new Proxy(args[0],{
          apply(body,that,pair) {
            const row = roster[cursor++];
            assert.equal(pair.length,2,path);
            assert.equal(pair[0],row.ctor,path);
            assert.equal(pair[1].name,row.name,path);
            active = begin(row.ctor);
            const value = Reflect.apply(body,that,pair);
            finish();
            active = undefined;
            return value;
          }
        });
        return Reflect.apply(fn,self,args);
      }
    });
  }
  return completion => {
    if (failure) {
      assert.equal(completion,active?.failure,path);
      errorOf(completion,ctx.Test262Error,failure.message,path);
      assert.deepEqual([calls,cursor,active.exited],[1,1,true],path);
      finish();
      return;
    }
    assert.equal(completion,undefined,path);
    if (solo) finish();
    else assert.deepEqual([calls,cursor],[1,roster.length],path);
  };
}

// Independent controls. These cases do not depend on whether a negative
// relative offset is resolved before or after coercion.
export function checkWithResizeControls() {
  const valid = prefix + "valid-typedarray-index-checked-after-coercions.js";
  assert.equal(withResizeDifference(valid),false);
  assert.equal(typedWithResizeProfile(valid),"typedWithResize");
  for (const path of withResizePaths) {
    const big = path.includes("/BigInt/");
    assert.equal(withResizeDifference(path),true);
    const row = {
      path,sha256:negative.get(path),phase:"positive",type:null,flags:[],modes:["sloppy","strict"],
      features:[...(big ? ["BigInt"] : []),"TypedArray","change-array-by-copy","resizable-arraybuffer"],
      includes:["testTypedArray.js"],harness:["assert.js","sta.js","testTypedArray.js"],
    };
    validateWithResizeDifference(row,"typedWithResize");
    for (const change of [{sha256:"0".repeat(64)},{path:valid},{modes:["sloppy"]}]) {
      assert.throws(() => validateWithResizeDifference({...row,...change},"typedWithResize"),assert.AssertionError);
    }
    assert.throws(() => validateWithResizeDifference(row,"typedWithExtend"),assert.AssertionError);
    assert.throws(() => typedWithResizePlan(row,"",new Map(),"typedWithResize"),assert.AssertionError);
  }
  // Same-size replacement and shrink-to-zero distinguish an actual resize
  // from suppressing the callback or unconditionally accepting every offset.
  for (const strict of [false,true]) for (const big of [false,true]) {
    const ctx = scriptContext();
    const ctor = big ? "BigInt64Array" : "Float64Array";
    const text = (strict ? '"use strict";\n' : "") +
      "const b = new ArrayBuffer(16,{maxByteLength:24});\n" +
      "const a = new " + ctor + "(b);\n" +
      "const same = a.with(-1,"+(big ? "7n" : "7")+");\n" +
      "let hits = 0, failure;\n" +
      "try { a.with(-1,{valueOf() { hits++; b.resize(0); return "+(big ? "1n" : "1")+"; }}); }\n" +
      "catch (e) { failure = e; }\n" +
      "({ hits, failure, same, length:a.length });";
    const out = new Script(text).runInContext(ctx,{timeout:1000});
    assert.equal(out.hits,1);
    assert.equal(out.length,0);
    assert.deepEqual(Array.from(out.same),big ? [0n,7n] : [0,7]);
    errorOf(out.failure,ctx.RangeError,"Invalid typed array index",ctor);
  }
  return 4;
}
