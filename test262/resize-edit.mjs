import assert from "node:assert/strict";

// The guest uses four views over each buffer. Compare the complete byte
// image, including cells outside the receiver and bytes exposed on growth.
function checkImage(path, C, buffer, values) {
  const sample = new C(values);
  assert.deepEqual(new Uint8Array(buffer),new Uint8Array(sample.buffer),path);
}

function parameters(method,step,kind,size,scalar) {
  if (method === "reverse") return [];
  if (method === "fill") return [scalar(step+1),step < 16 ? undefined : 1,
    step < 16 ? undefined : (kind % 2 ? 2 : 3)];
  if (size <= 1) return [0,kind === 2 ? 0 : 1,1];
  return [0,size === 3 || kind % 2 ? 1 : 2];
}

// The arguments in these three scripts are small nonnegative integers.
// Read from a snapshot even where the source and destination overlap.
function edit(values,method,offset,length,args) {
  const out = [...values];
  for (let i = 0; i < length; i++) {
    if (method === "reverse") out[offset+i] = values[offset+length-1-i];
    if (method === "fill" && i >= (args[1] ?? 0) && i < (args[2] ?? length))
      out[offset+i] = args[0];
    if (method === "copyWithin" && i+args[1] < Math.min(length,args[2] ?? length))
      out[offset+i] = values[offset+i+args[1]];
  }
  return out;
}

export function observeEdit(ctx,path,roster) {
  const method = path.split("/").at(-2);
  assert.ok(["copyWithin","fill","reverse"].includes(method),path);
  const sizes = method === "fill" ? [4,3,1,6,6] : [4,3,1,0,6];
  const buffers = new Set(), views = new Set(), order = [];
  const methods = ctx.Array.prototype, blocks = ctx.ArrayBuffer.prototype;
  let calls = 0, resized = 0, active, expected, current;
  blocks.resize = new Proxy(blocks.resize,{
    apply(fn,self,args) {
      assert.equal(self,active,path);
      assert.equal(calls%4,0,path);
      assert.ok(calls%20,path);
      const next = calls%20 / 4;
      assert.notEqual(sizes[next-1],sizes[next],path);
      assert.equal(self.byteLength,sizes[next-1]*current.BYTES_PER_ELEMENT,path);
      assert.deepEqual(Array.from(args),[sizes[next]*current.BYTES_PER_ELEMENT],path);
      checkImage(path,current,self,expected);
      const result = Reflect.apply(fn,self,args);
      const zero = current.name.includes("Big") ? 0n : 0;
      expected = Array.from({length:sizes[next]},(_,i) => expected[i] ?? zero);
      checkImage(path,current,self,expected);
      resized++;
      return result;
    },
  });
  methods[method] = new Proxy(methods[method],{
    apply(fn,self,args) {
      if (!ArrayBuffer.isView(self)) return Reflect.apply(fn,self,args);
      const step = calls%20, round = Math.floor(step/4), size = sizes[round];
      const C = roster[Math.floor(calls/20)];
      assert.ok(C,path);
      const scalar = C.name.includes("Big") ? BigInt : Number;
      const kind = size <= 1 ? [0,1,3,2][step%4] : step%4;
      if (step === 0) {
        current = C;
        active = self.buffer;
        assert.ok(!buffers.has(active),path);
        buffers.add(active);
        assert.equal(active.maxByteLength,8*C.BYTES_PER_ELEMENT,path);
        expected = Array.from({length:4},() => scalar(0));
      }
      if (round === 0) {
        assert.ok(!views.has(self),path);
        views.add(self);
        order[kind] = self;
      }
      assert.equal(self,order[kind],path);
      assert.equal(self.buffer,active,path);
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.equal(active.byteLength,size*C.BYTES_PER_ELEMENT,path);
      const offset = kind%2*2;
      const length = kind < 2 ? (size >= 4 ? 4-offset : 0) : Math.max(0,size-offset);
      assert.equal(self.length,length,path);
      assert.equal(self.byteOffset,length ? offset*C.BYTES_PER_ELEMENT : 0,path);
      assert.deepEqual(Array.from(args),parameters(method,step,kind,size,scalar),path);
      if (method === "reverse" && kind === 0)
        expected = Array.from({length:size},(_,i) => scalar(2*i));
      if (method === "copyWithin" && (kind === 0 || size === 6 || (size === 4 && kind < 3)))
        expected = Array.from({length:size},(_,i) => scalar(i));
      checkImage(path,C,active,expected);
      expected = edit(expected,method,offset,length,args);
      assert.equal(Reflect.apply(fn,self,args),self,path);
      checkImage(path,C,active,expected);
      calls++;
      return self;
    },
  });
  return () => {
    assert.equal(calls,20*roster.length,path);
    assert.equal(resized,(method === "fill" ? 3 : 4)*roster.length,path);
    assert.equal(buffers.size,roster.length,path);
    assert.equal(views.size,4*roster.length,path);
  };
}

export { checkImage, parameters, edit };
