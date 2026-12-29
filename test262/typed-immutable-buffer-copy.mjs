import assert from "node:assert/strict";
import { immutableBufferVM } from "./immutable-buffer-vm.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/transferToImmutable/to-larger.js",{"sha256":"66e3d8eb99986f10be19c7be6d01eefb263b1db3faa72884f7d7da91b71c73c3","kind":"to-larger","profile":"typedImmutableBufferCopy","shared":false,"probes":72,"larger":true,"features":["Uint8Array","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/ArrayBuffer/prototype/transferToImmutable/to-same-or-smaller.js",{"sha256":"e276b0789bc69c0edb9d8b57dd7560252c6aea0773724fb639634d47e4ed700b","kind":"to-same-or-smaller","profile":"typedImmutableBufferCopy","shared":false,"probes":144,"larger":false,"features":["Uint8Array","immutable-arraybuffer"],"includes":["compareArray.js"]}],
]);

function instrument(ctx,spec,path) {
  const buffer = ctx.ArrayBuffer.prototype, bytes = ctx.Uint8Array.prototype;
  const typed = Object.getPrototypeOf(bytes);
  const schedule = [];
  const makers = ["fixed","resizable","shrunk","grown"];
  const args = spec.larger ? [5,8,9] : [undefined,0,1,2,3,4];
  for (const [i,maker] of makers.entries()) {
    for (const [j,arg] of args.entries()) {
      const n = arg ?? 4;
      schedule.push({maker,i,j:spec.larger ? j : j-1,arg,n,
        label:maker+"(4).transferToImmutable("+arg+")",
        contents:Array.from({length:n},(_,k) => k<4 ? k+1 : 0)});
    }
  }
  const get = ["byteLength","maxByteLength","resizable","immutable","detached"]
    .map(k => Object.getOwnPropertyDescriptor(buffer,k).get);
  const state = ab => get.map(f => Reflect.apply(f,ab,[]));
  const retained = new Set();
  let index = 0, probes = 0, resized, sliced, moved;
  const current = () => {
    const row = schedule[index];
    assert.ok(row,path);
    assert.equal(ctx.i,row.i,path);
    assert.equal(ctx.j,row.j,path);
    assert.equal(ctx.name,row.maker,path);
    assert.equal(ctx.newLength,row.arg,path);
    assert.equal(ctx.label,row.label,path);
    return row;
  };
  const fresh = b => {
    assert.equal(Object.getPrototypeOf(b),buffer,path);
    assert.ok(!retained.has(b),path);
    retained.add(b);
  };
  const monitor = (obj,k,apply) => {
    const d = Object.getOwnPropertyDescriptor(obj,k);
    Object.defineProperty(obj,k,{...d,value:new Proxy(d.value,{apply})});
  };
  monitor(buffer,"resize",(fn,self,a) => {
    const row = current();
    assert.ok(row.i >= 2 && !resized && !sliced && !moved,path);
    const original = row.i===2 ? 8 : 2;
    const maximum = row.i===2 ? 8 : 4;
    assert.deepEqual([...a],[4],path);
    assert.deepEqual(state(self),[original,maximum,true,false,false],path);
    const result = Reflect.apply(fn,self,a);
    assert.deepEqual(state(self),[4,maximum,true,false,false],path);
    assert.deepEqual([...new ctx.Uint8Array(self)],[0,0,0,0],path);
    resized = self;
    return result;
  });
  monitor(typed,"slice",(fn,self,a) => {
    const row = current();
    assert.ok(!spec.larger && !sliced && !moved,path);
    assert.equal(self,ctx.sourceView,path);
    assert.deepEqual([...a],[0,row.arg],path);
    assert.deepEqual([...self],[1,2,3,4],path);
    sliced = Reflect.apply(fn,self,a);
    assert.equal(Object.getPrototypeOf(sliced),bytes,path);
    assert.deepEqual([...sliced],row.contents,path);
    fresh(sliced.buffer);
    return sliced;
  });
  monitor(buffer,"transferToImmutable",(fn,self,a) => {
    const row = current();
    assert.equal(moved,undefined,path);
    assert.equal(ctx.source,self,path);
    assert.equal(ctx.sourceView.buffer,self,path);
    assert.equal(ctx.k,spec.larger ? row.n : 4,path);
    assert.equal(Object.getPrototypeOf(ctx.sourceView),bytes,path);
    assert.deepEqual([...ctx.sourceView],[1,2,3,4],path);
    assert.deepEqual([...a],[row.arg],path);
    assert.equal(resized,row.i>=2 ? self : undefined,path);
    const maximum = row.i===1 || row.i===2 ? 8 : 4;
    assert.deepEqual(state(self),[4,maximum,row.i!==0,false,false],path);
    fresh(self);
    if (spec.larger) {
      assert.equal(sliced,undefined,path);
      assert.equal(Object.getPrototypeOf(ctx.expectDestContents),ctx.Array.prototype,path);
    } else {
      assert.equal(ctx.expectDestContents,sliced,path);
    }
    assert.deepEqual([...ctx.expectDestContents],row.contents,path);
    moved = Reflect.apply(fn,self,a);
    fresh(moved);
    assert.deepEqual(state(self),[0,0,row.i!==0,false,true],path);
    assert.equal(ctx.sourceView.length,0,path);
    assert.deepEqual(state(moved),[row.n,row.n,false,true,false],path);
    return moved;
  });
  monitor(ctx.assert,"sameValue",(fn,self,a) => {
    const row = current();
    assert.ok(moved && moved===ctx.dest,path);
    const field = probes%6;
    const keys = ["source detached","is immutable","is not resizable","byteLength","maxByteLength"];
    assert.ok(field<5,path);
    const v = [true,true,false,row.n,row.n][field];
    assert.deepEqual([...a],[v,v,row.label+" "+keys[field]],path);
    const value = Reflect.apply(fn,self,a);
    ++probes;
    return value;
  });
  monitor(ctx.assert,"compareArray",(fn,self,a) => {
    const row = current();
    assert.equal(probes%6,5,path);
    assert.equal(a.length,3,path);
    assert.equal(a[0],ctx.destView,path);
    assert.equal(a[1],ctx.expectDestContents,path);
    assert.equal(a[2],row.label+" contents",path);
    assert.equal(Object.getPrototypeOf(a[0]),bytes,path);
    assert.equal(a[0].buffer,moved,path);
    for (const view of [a[0],a[1]]) assert.deepEqual([...view],row.contents,path);
    const value = Reflect.apply(fn,self,a);
    resized = sliced = moved = undefined;
    ++index;
    ++probes;
    return value;
  });
  return () => {
    assert.equal(index,schedule.length,path);
    assert.equal(ctx.i,4,path);
    assert.equal(ctx.j,spec.larger ? 3 : 5,path);
    assert.equal(retained.size,index*(spec.larger ? 2 : 3),path);
    assert.deepEqual([...ctx.sourceMakers].map(f => f.name),makers,path);
    return probes;
  };
}

export const { identify:typedImmutableBufferCopyProfile, metadata:typedImmutableBufferCopyMetadata,
  observe:observeTypedImmutableBufferCopy } = immutableBufferVM(import.meta.url,cases,instrument);
