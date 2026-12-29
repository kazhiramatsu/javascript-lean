import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const sourcePath = "test/built-ins/TypedArray/prototype/sort/sort-tonumber.js";
const hash = "06b2afea445d7d8fbd24918427fd38ea76e9a94aa9f87304de48b1f974364cfa";
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"],
]);

export const typedSortDetachPaths = [sourcePath];
export function typedSortDetachProfile(path) {
  if (path === sourcePath) return "typedSortDetach";
}
export function validateTypedSortDetach(row,profile) {
  assert.equal(profile,"typedSortDetach",row.path);
  assert.equal(row.path,sourcePath);
  assert.equal(row.sha256,hash,row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["TypedArray"],
      ["testTypedArray.js","detachArrayBuffer.js"],Array.from(helpers.keys())],row.path);
}

// Test262 asks the host for DetachArrayBuffer. Calling transfer on
// the same detached buffer twice would impose a different precondition.
function fresh(row,harness) {
  const ctx = scriptContext();
  new Script(`((transfer, detached, apply) => {
    const host = Object.freeze({
      detachArrayBuffer(buffer) {
        if (!apply(detached,buffer,[])) apply(transfer,buffer,[0]);
      }
    });
    Object.defineProperty(globalThis, "$262", {value:host});
  })(ArrayBuffer.prototype.transfer,
     Object.getOwnPropertyDescriptor(ArrayBuffer.prototype,"detached").get,
     Reflect.apply)`).runInContext(ctx,{timeout:1000});
  for (const name of row.harness)
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  return ctx;
}

function observe(ctx,path) {
  const roster = factoryRoster(ctx,false,false,true);
  let helpersSeen = 0, visits = 0, s;
  const records = new Set();
  function hook(target,key,apply) {
    target[key] = new Proxy(target[key],{apply});
  }
  hook(ctx,"testWithTypedArrayConstructors",(fn,self,args) => {
    assert.equal(++helpersSeen,1,path);
    assert.equal(args.length,4,path);
    assert.equal(args[1],null,path);
    assert.equal(args[2],null,path);
    assert.deepEqual(Array.from(args[3]),["immutable"],path);
    args[0] = new Proxy(args[0],{apply(body,receiver,pair) {
      const row = roster[visits++];
      assert.equal(pair.length,2,path);
      assert.equal(pair[0],row.ctor,path);
      assert.equal(pair[1].name,row.name,path);
      s = {C:row.ctor,kind:row.name,made:0,sorted:0,calls:0,cuts:0,hints:0,checks:0};
      const factory = new Proxy(pair[1],{apply(make,that,input) {
        assert.equal(++s.made,1,path);
        assert.deepEqual(Array.from(input),[4],path);
        return Reflect.apply(make,that,input);
      }});
      const result = Reflect.apply(body,receiver,[pair[0],factory]);
      assert.deepEqual([s.made,s.sorted,s.checks],[1,1,1],path);
      assert.ok(s.calls > 0,path);
      assert.equal(s.calls,s.cuts,path);
      assert.equal(s.cuts,s.hints,path);
      s = undefined;
      return result;
    }});
    return Reflect.apply(fn,self,args);
  });
  hook(ctx,"$DETACHBUFFER",(fn,self,args) => {
    assert.equal(s.phase,"compare",path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],s.buffer,path);
    assert.equal(s.buffer.detached,s.cuts > 0,path);
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    assert.equal(s.buffer.detached,true,path);
    assert.equal(++s.cuts,s.calls,path);
    s.phase = "cut";
    return result;
  });
  hook(Object.getPrototypeOf(ctx.Int8Array.prototype),"sort",(fn,self,args) => {
    assert.equal(s.made,1,path);
    assert.equal(++s.sorted,1,path);
    assert.equal(Object.getPrototypeOf(self),s.C.prototype,path);
    assert.deepEqual(Array.from(self),[0,0,0,0],path);
    s.buffer = self.buffer;
    const bytes = 4*s.C.BYTES_PER_ELEMENT;
    const grow = s.kind === "bound makeGrownArrayBuffer";
    const larger = ["bound makeResizableArrayBuffer","bound makeShrunkArrayBuffer"].includes(s.kind);
    assert.equal(s.buffer.byteLength,bytes,path);
    assert.equal(s.buffer.resizable,grow || larger,path);
    assert.equal(s.buffer.maxByteLength,larger ? 2*bytes : bytes,path);
    assert.equal(args.length,1,path);
    s.phase = "sorting";
    args[0] = new Proxy(args[0],{apply(cmp,receiver,pair) {
      assert.equal(s.phase,"sorting",path);
      assert.equal(receiver,undefined,path);
      assert.deepEqual(Array.from(pair),[0,0],path);
      ++s.calls;
      s.phase = "compare";
      const value = Reflect.apply(cmp,receiver,pair);
      assert.equal(s.phase,"cut",path);
      assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
      const k = ctx.Symbol.toPrimitive;
      assert.deepEqual(Reflect.ownKeys(value),[k],path);
      assert.ok(!records.has(value) && !records.has(value[k]),path);
      records.add(value);
      records.add(value[k]);
      s.phase = "returned";
      hook(value,k,(convert,that,hints) => {
        assert.equal(s.phase,"returned",path);
        assert.equal(that,value,path);
        assert.deepEqual(Array.from(hints),["number"],path);
        assert.equal(self.buffer,s.buffer,path);
        assert.equal(s.buffer.detached,true,path);
        const out = Reflect.apply(convert,that,hints);
        assert.equal(out,undefined,path);
        assert.equal(++s.hints,s.calls,path);
        s.phase = "sorting";
        return out;
      });
      return value;
    }});
    const out = Reflect.apply(fn,self,args);
    assert.equal(s.phase,"sorting",path);
    assert.equal(out,self,path);
    assert.equal(self.buffer,s.buffer,path);
    assert.equal(s.buffer.detached,true,path);
    assert.equal(self.length,0,path);
    s.phase = "done";
    return out;
  });
  hook(ctx.assert,"sameValue",(fn,self,args) => {
    assert.equal(s.phase,"done",path);
    assert.deepEqual(Array.from(args),[true,true],path);
    ++s.checks;
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(helpersSeen,1,path);
    assert.equal(visits,roster.length,path);
    assert.equal(s,undefined,path);
  };
}

export function observeTypedSortDetach({row,source,profile},harness) {
  validateTypedSortDetach(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  for (const mode of row.modes) {
    const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(raw,{filename:row.path});
    const run = ctx => script.runInContext(ctx,{timeout:1000});
    assert.equal(run(fresh(row,harness)),undefined,row.path);
    const ctx = fresh(row,harness);
    const check = observe(ctx,row.path);
    check(run(ctx));
  }
  return row.modes.length;
}
