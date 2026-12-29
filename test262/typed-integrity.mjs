import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";

// Each input is replayed in its own realm. The helper creates subclasses
// with Function. Check the exact script and helper bytes before permitting it.
const cases = new Map([
  ["test/built-ins/Object/defineProperty/typedarray-backed-by-resizable-buffer.js", {
    profile:"typedDefineSeries", digest:"1d1b18e31ab8d6471c6bb1b098aedeca99a5bf71fd66f1de10417526bb635846",
    loops:[{ resize:[3,1,0,6], throws:15, compare:17, convert:28 }],
  }],
  ["test/built-ins/Object/defineProperties/typedarray-backed-by-resizable-buffer.js", {
    profile:"typedDefineSeries", digest:"a25abf802f1e0c9b06e828f341a039e55141537d9a96c85197a490ed525040d5",
    loops:[{ resize:[3,1,0,6], throws:15, compare:17, convert:28 }],
  }],
  ["test/built-ins/Object/defineProperty/coerced-P-grow.js", {
    profile:"typedDefineResize", digest:"8a91d112a3e751dd92e8c9e24c2c70e6dd1686fbff1fa8c418f314efcfe233d4",
    loops:[
      { resize:[2,6], compare:1, convert:1 },
      { resize:[6], compare:1, convert:1 },
    ],
  }],
  ["test/built-ins/Object/defineProperty/coerced-P-shrink.js", {
    profile:"typedDefineResize", digest:"ceef977ff7f48c36aad42edb399e037881d59113f50278bbf4fbd0bce7804ac7",
    loops:[
      { resize:[2], throws:1, convert:1 },
      { resize:[2], throws:1, convert:1 },
    ],
  }],
  ["test/built-ins/Object/freeze/typedarray-backed-by-resizable-buffer.js", {
    profile:"typedFreeze", digest:"f14dd66d0ce75e72910f9c8b0539bea247bac283ed7c78f0109222c593fbf3e9",
    loops:[
      { freeze:[[4,0,4],[4,2,2],[4,0,4],[4,2,2]], throws:4 },
      { freeze:[[4,0,0],[4,2,0],[4,4,0]], throws:3 },
      { freeze:[[2,2,0],[0,0,0]], throws:2, resize:[2,0] },
    ],
  }],
]);

export const typedIntegrityProfiles = new Set(Array.from(cases.values(), c => c.profile));

export function typedIntegrityMetadata(row, profile) {
  const { path } = row, plan = cases.get(path);
  assert.ok(plan && plan.profile === profile,path);
  assert.equal(row.sha256,plan.digest,path);
  const includes = ["resizableArrayBufferUtils.js"];
  if (profile !== "typedFreeze") includes.unshift("compareArray.js");
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["resizable-arraybuffer"],includes,
      ["assert.js","sta.js",...includes]],path);
  return plan;
}

function monitor(ctx, path, loops) {
  const roster = constructors(ctx,path);
  const scope = new Script("({Object,TypeError,ArrayBuffer,assert})").runInContext(ctx,{timeout:1000});
  const schedule = loops.flatMap(loop => roster.map(C => ({ loop, C })));
  const buffers = new Set(), views = new Set();
  let step = 0, current;
  function finish() {
    if (!current) return;
    const { loop, seen } = current;
    assert.deepEqual(seen,{
      freeze:loop.freeze?.length ?? 0, resize:loop.resize?.length ?? 0, throws:loop.throws ?? 0,
      compare:loop.compare ?? 0, convert:loop.convert ?? 0,
    },path);
  }
  function watch(owner,key,call) {
    const original = owner[key];
    assert.equal(typeof original,"function",path);
    owner[key] = new Proxy(original, {apply(target,receiver,args) {
      return call(args,() => Reflect.apply(target,receiver,args),receiver);
    }});
  }
  watch(ctx,"CreateResizableArrayBuffer",(args,run) => {
    finish();
    assert.ok(step < schedule.length,path);
    const { C, loop } = schedule[step++], unit = C.BYTES_PER_ELEMENT;
    assert.deepEqual([...args],[4*unit,8*unit],path);
    const buffer = run();
    assert.equal(buffer.resizable,true,path);
    assert.equal(buffer.byteLength,4*unit,path);
    assert.equal(buffer.maxByteLength,8*unit,path);
    assert.equal(buffers.has(buffer),false,path);
    buffers.add(buffer);
    current = { C, loop, buffer, unit, seen:{freeze:0,resize:0,throws:0,compare:0,convert:0} };
    return buffer;
  });
  watch(scope.ArrayBuffer.prototype,"resize",([size],run,receiver) => {
    const { buffer, loop, unit, seen } = current;
    assert.equal(buffer,receiver,path);
    assert.equal(size,loop.resize[seen.resize++]*unit,path);
    const result = run();
    assert.equal(buffer.byteLength,size,path);
    return result;
  });
  watch(scope.assert,"throws",([error],run) => {
    assert.equal(error,scope.TypeError,path);
    const result = run();
    current.seen.throws++;
    return result;
  });
  if (loops[0].freeze) {
    watch(scope.Object,"freeze",([view],run) => {
      const { C, loop, unit, seen, buffer } = current;
      assert.equal(Object.getPrototypeOf(view),C.prototype,path);
      assert.equal(view.buffer,buffer,path);
      assert.equal(views.has(view),false,path);
      views.add(view);
      assert.deepEqual([buffer.byteLength / unit,view.byteOffset / unit,view.length],
        loop.freeze[seen.freeze++],path);
      assert.equal(Object.isExtensible(view),true,path);
      try {
        run();
      } catch (error) {
        assert.equal(error.constructor,scope.TypeError,path);
        assert.equal(Object.isExtensible(view),true,path);
        throw error;
      }
      assert.fail(path);
    });
  } else {
    watch(scope.assert,"compareArray",(_,run) => {
      const result = run();
      current.seen.compare++;
      return result;
    });
    watch(ctx,"MayNeedBigInt",([view,n],run) => {
      const { C, buffer, seen } = current;
      assert.equal(view.buffer,buffer,path);
      assert.equal(Object.getPrototypeOf(view),C.prototype,path);
      const result = run();
      assert.equal(result,C.name.includes("Big") ? BigInt(n) : n,path);
      seen.convert++;
      return result;
    });
  }
  return () => {
    finish();
    assert.equal(step,schedule.length,path);
    assert.equal(buffers.size,step,path);
  };
}

export function typedIntegrityPlan(row,source,harness,profile) {
  const { loops, digest } = typedIntegrityMetadata(row,profile);
  assert.equal(sha256(source),digest,row.path);
  verifyResizeHelpers(row,harness,profile !== "typedFreeze");
  return ctx => monitor(ctx,row.path,loops);
}
