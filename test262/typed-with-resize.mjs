import assert from "node:assert/strict";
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
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,schedule(row.path));
}

function observe(ctx,path,[area,before,limit,next,i,v,inIndex = false]) {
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
      const throws = i < 0 ? ctx.RangeError : area === "DraftShrink" ? ctx.TypeError : null;
      if (throws) {
        try {
          Reflect.apply(fn,self,args);
        } catch (error) {
          assert.equal(active.stage,4,path);
          assert.equal(Object.getPrototypeOf(error),throws.prototype,path);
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
      const expected = before.map((_,j) => j === i ? v : after[j] ?? fill);
      assert.deepEqual(Array.from(out),expected,path);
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
    assert.equal(completion,undefined,path);
    if (solo) finish();
    else assert.deepEqual([calls,cursor],[1,roster.length],path);
  };
}
