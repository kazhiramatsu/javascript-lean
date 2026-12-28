import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";

const files = new Map([
  ["entries/resizable-buffer-grow-mid-iteration.js","2b1ee89243907f069b62c4d0dac03a6f4cc43ed0044fd4153f9e0fa9bf35b156"],
  ["entries/resizable-buffer-shrink-mid-iteration.js","112d0cf24648a94f022a101810fd38daef3e0083cf48b69b338b158959ca0249"],
  ["entries/resizable-buffer.js","99c99fe9cac79fc988482a08cffe2397ca3420ef8631277fc0b395ed02a98905"],
  ["keys/resizable-buffer-grow-mid-iteration.js","a8b0b7d2cfed389decc58a670657d4f680d58102846012769c587e613a3eab9f"],
  ["keys/resizable-buffer-shrink-mid-iteration.js","a0e9e8d8ce4934394eab5e75f96863e989cd023193c07c0efd38b8452ad26e6c"],
  ["keys/resizable-buffer.js","5324b067bf4fa79b8d6fc65b2b0dd2d611d7cc4279623c581eca3e180b5922f2"],
  ["values/resizable-buffer-grow-mid-iteration.js","85750109fe39a06fc07061591a616cb3a4e56327acf82657aa17a35cb16e3858"],
  ["values/resizable-buffer-shrink-mid-iteration.js","de381f006680402b748f6616cc872fbf25aa50ebee28921a0a06e2a8b0b55fd9"],
  ["values/resizable-buffer.js","a0032919c96ad87d6d4a7cb6ae682f06e3f198ca1b08e6999f9675fff5ecb5e1"],
]);

const root = "test/built-ins/Array/prototype/";
const includes = ["compareArray.js","resizableArrayBufferUtils.js"];

export function resizeProfile(path) {
  const key = path.slice(root.length);
  if (path.startsWith(root) && files.has(key))
    return key.endsWith("/resizable-buffer.js") ? "iteratorRegrow" : "iteratorResize";
}

export function resizeMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === resizeProfile(path),path);
  assert.equal(files.get(path.slice(root.length)),row.sha256,path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],includes,["assert.js","sta.js",...includes]],path);
}

export function resizePlan(row,source,profile,harness) {
  const {path} = row;
  resizeMetadata(row,profile);
  assert.equal(createHash("sha256").update(source).digest("hex"),row.sha256,path);
  verifyResizeHelpers(row,harness);
  return ctx => {
    const roster = constructors(ctx,path);
    if (profile === "iteratorRegrow") return observeRegrow(ctx,path,roster);
    return observeResize(ctx,path,roster);
  };
}

// The uninstrumented run always executes first. In a fresh second realm,
// observe the specific iterator inside TestIterationAndResize. A TypeError
// from reading expected.length when expected is null cannot satisfy this check.
function observeResize(ctx,path,roster) {
  const kind = path.slice(root.length).split("/")[0];
  const grow = path.includes("-grow-");
  const iteratorProto = new Script("Object.getPrototypeOf([][Symbol.iterator]())").runInContext(ctx);
  const fresh = new Set();
  let calls = 0, typeErrors = 0;
  ctx.TestIterationAndResize = new Proxy(ctx.TestIterationAndResize,{
    apply(fn,self,args) {
      const [iterator,expected,buffer,trigger,bytes] = args;
      assert.equal(args.length,5,path);
      const position = Math.floor(calls / roster.length);
      assert.ok(position < 4,path);
      const C = roster[calls++ % roster.length];
      const width = C.BYTES_PER_ELEMENT;
      const offset = 2 * (position % 2);
      const fixed = position < 2;
      const throws = !grow && fixed;
      const size = grow ? 6 : 3;
      assert.equal(trigger,!grow && position === 1 && kind === "entries" ? 1 : 2,path);
      assert.equal(expected === null,throws,path);
      assert.equal(bytes,size * width,path);
      assert.deepEqual([buffer.byteLength,buffer.maxByteLength],[4 * width,8 * width],path);
      assert.equal(Object.getPrototypeOf(iterator),iteratorProto,path);
      assert.equal(iterator.next,iteratorProto.next,path);
      assert.equal(fresh.has(buffer),false,path);
      fresh.add(buffer);
      const initial = 4 - offset;
      const count = throws ? trigger : fixed ? initial : Math.max(trigger,size - offset);
      let seen = 0, ended = false, failure;
      Object.defineProperty(iterator,"next",{configurable:true,value:new Proxy(iterator.next,{
        apply(next,receiver,values) {
          assert.equal(receiver,iterator,path);
          assert.equal(values.length,0,path);
          assert.equal(ended,false,path);
          assert.equal(buffer.byteLength,(seen < trigger ? 4 : size) * width,path);
          let result;
          try {
            result = Reflect.apply(next,receiver,values);
          } catch (err) {
            assert.ok(throws && seen === count,path);
            assert.equal(err.constructor,ctx.TypeError,path);
            failure = err;
            ended = true;
            throw err;
          }
          if (seen === count) {
            assert.ok(!throws && result.done === true,path);
            assert.equal(result.value,undefined,path);
            ended = true;
          } else {
            assert.equal(result.done,false,path);
            const n = seen < initial ? 2 * (offset + seen) : 0;
            const value = C.name.includes("Big") ? BigInt(n) : n;
            if (kind === "entries") {
              assert.ok(Array.isArray(result.value),path);
              assert.deepEqual([...result.value],[seen,value],path);
            } else assert.equal(result.value,kind === "keys" ? seen : value,path);
            seen++;
          }
          return result;
        }
      })});
      try {
        const result = Reflect.apply(fn,self,args);
        assert.ok(ended && !throws,path);
        return result;
      } catch (err) {
        assert.ok(throws && ended && failure === err,path);
        typeErrors++;
        throw err;
      } finally {
        delete iterator.next;
      }
    }
  });
  return () => {
    assert.equal(calls,4 * roster.length,path);
    assert.equal(typeErrors,grow ? 0 : 2 * roster.length,path);
  };
}

function observeRegrow(ctx,path,roster) {
  const buffers = new Set();
  const trace = [];
  const proto = ctx.ArrayBuffer.prototype;
  proto.resize = new Proxy(proto.resize,{
    apply(fn,self,args) {
      const index = Math.floor(trace.length / 4);
      const step = trace.length % 4;
      assert.ok(index < roster.length,path);
      const width = roster[index].BYTES_PER_ELEMENT;
      if (step === 0) {
        assert.equal(buffers.has(self),false,path);
        buffers.add(self);
      } else assert.equal(self,trace.at(-1),path);
      assert.equal(self.byteLength,[4,3,1,0][step] * width,path);
      assert.equal(self.maxByteLength,8 * width,path);
      assert.deepEqual([...args],[[3,1,0,6][step] * width],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(self.byteLength,args[0],path);
      trace.push(self);
      return result;
    }
  });
  return () => {
    assert.equal(trace.length,4 * roster.length,path);
    assert.equal(buffers.size,roster.length,path);
  };
}
