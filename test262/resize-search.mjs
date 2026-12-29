import assert from "node:assert/strict";

// Search the original four-element window against the current view. Get
// sees undefined outside the view, whereas HasProperty fails there.
export function searchWindow(method,view,needle,from) {
  const back = method === "lastIndexOf", includes = method === "includes";
  const k = from ?? (back ? 3 : 0);
  const at = k < 0 ? 4 + k : k;
  for (let i = back ? Math.min(at,3) : Math.max(at,0); i >= 0 && i < 4; i += back ? -1 : 1) {
    if (!includes && i >= view.length) continue;
    if (view[i] === needle) return includes ? true : i;
  }
  return includes ? false : -1;
}

// In the second realm, observe the call to valueOf and its nested resize
// exactly once. The first realm executes the original script unchanged.
export function observeSearch(ctx,path,roster,{typed=false}={}) {
  const method = path.split("/").at(-2);
  const shrink = [[0,2,0],[0,2,0],[2,2,0]], grow = [[6,6,0],[6,6,-4]];
  if (method === "lastIndexOf") {
    for (const step of shrink) step[2] = 2;
    grow[0][2] = -1;
  }
  const steps = method === "includes" ? [...shrink,...grow] : path.endsWith("-grow.js") ? grow : shrink;
  const seen = new Set(), buffers = ctx.ArrayBuffer.prototype;
  const methods = typed ? Object.getPrototypeOf(ctx.Int8Array.prototype) : ctx.Array.prototype;
  let calls = 0, active, first;
  buffers.resize = new Proxy(buffers.resize,{
    apply(fn,self,args) {
      assert.ok(active?.inside && !active.changed,path);
      assert.equal(self,first.buffer,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],active.size * first.BYTES_PER_ELEMENT,path);
      active.changed = true;
      return Reflect.apply(fn,self,args);
    }
  });
  methods[method] = new Proxy(methods[method],{
    apply(fn,self,args) {
      if (!ArrayBuffer.isView(self)) return Reflect.apply(fn,self,args);
      const index = Math.floor(calls / 2);
      const C = roster[index % roster.length];
      const step = steps[Math.floor(index / roster.length)];
      assert.ok(step && !active,path);
      const [length,size,offset] = step;
      assert.equal(self.constructor,C,path);
      assert.equal(self.length,4,path);
      assert.equal(self.byteOffset,0,path);
      const buffer = self.buffer, width = C.BYTES_PER_ELEMENT;
      assert.equal(buffer.byteLength,4*width,path);
      assert.equal(buffer.maxByteLength,8*width,path);
      const before = Array.from(self);
      if (typed) {
        const n = typeof before[0] === "bigint" ? BigInt : Number;
        const part = Math.floor(index / roster.length);
        const growPart = method === "includes" ? part-3 : part;
        const initial = size === 6 ? (growPart === 0 ? [1,1,1,1] :
            method === "lastIndexOf" ? [0,0,0,0] : [1,0,0,0]) :
          method !== "includes" && part === 2 ? [0,1,2,3] : [0,0,0,0];
        assert.deepEqual(before,initial.map(n),path);
        const target = size === 6 ? n(growPart && method !== "lastIndexOf" ? 1 : 0)
          : method === "includes" ? (part === 1 ? n(0) : undefined)
          : part === 1 && calls % 2 ? undefined : n(part === 2 ? 2 : 0);
        assert.equal(args[0],target,path);
      }
      if (++calls % 2 === 1) {
        assert.ok(!seen.has(buffer),path);
        seen.add(buffer);
        first = self;
        assert.equal(args.length,offset === -4 ? 2 : 1,path);
        if (args.length === 2) assert.equal(args[1],-4,path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,searchWindow(method,before,...args),path);
        assert.deepEqual(Array.from(self),before,path);
        return result;
      }
      assert.equal(self,first,path);
      assert.equal(args.length,2,path);
      const coercion = args[1];
      active = { size, called:false, inside:false, changed:false };
      coercion.valueOf = new Proxy(coercion.valueOf,{
        apply(fn,receiver,params) {
          assert.equal(receiver,coercion,path);
          assert.equal(params.length,0,path);
          assert.ok(!active.called,path);
          active.called = active.inside = true;
          const k = Reflect.apply(fn,receiver,params);
          active.inside = false;
          assert.ok(active.changed,path);
          assert.equal(k,offset,path);
          return k;
        }
      });
      const result = Reflect.apply(fn,self,args);
      assert.ok(active.called && active.changed,path);
      active = undefined;
      assert.equal(buffer.byteLength,size*width,path);
      assert.equal(self.length,length,path);
      const zero = typeof before[0] === "bigint" ? 0n : 0;
      const words = before.concat([zero,zero]).slice(0,size);
      assert.deepEqual(Array.from(new C(buffer)),words,path);
      assert.equal(result,searchWindow(method,words.slice(0,length),args[0],offset),path);
      return result;
    }
  });
  return () => {
    assert.equal(calls,2*roster.length*steps.length,path);
    assert.equal(seen.size,roster.length*steps.length,path);
    assert.equal(active,undefined,path);
  };
}

// Verify helper identity, successful stores and visible contents. In
// indexOf the last two assignments use indices 4 and 5 of a length-4
// view. They cannot contribute a stored NaN to the search.
export function observeFloats(ctx,path,roster,floats,{typed=false}={}) {
  const method = path.split("/").at(-2), includes = method === "includes";
  const names = ["Float32Array","Float64Array","MyFloat32Array"];
  if (roster.some(C => C.name === "Float16Array")) names.push("Float16Array");
  assert.deepEqual(floats,names.map(name => roster.find(C => C.name === name)),path);
  const expected = includes ? [-Infinity,Infinity,NaN,0] : [-Infinity,-Infinity,Infinity,Infinity];
  const methods = typed ? Object.getPrototypeOf(ctx.Int8Array.prototype) : ctx.Array.prototype;
  const seen = new Set();
  const indices = typed && method === "lastIndexOf" ? [1,3,-1] : [0,2,-1];
  let calls = 0, view;
  methods[method] = new Proxy(methods[method],{
    apply(fn,self,args) {
      if (!ArrayBuffer.isView(self)) return Reflect.apply(fn,self,args);
      const C = floats[Math.floor(calls/3)], i = calls++ % 3;
      assert.ok(C && self.constructor === C,path);
      assert.equal(self.byteOffset,0,path);
      assert.equal(self.buffer.byteLength,4*C.BYTES_PER_ELEMENT,path);
      assert.equal(self.buffer.maxByteLength,8*C.BYTES_PER_ELEMENT,path);
      if (!i) {
        assert.ok(!seen.has(self.buffer),path);
        seen.add(self.buffer);
        view = self;
      }
      assert.equal(view,self,path);
      assert.deepEqual(Array.from(self),expected,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],[-Infinity,Infinity,NaN][i],path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(value,includes ? true : indices[i],path);
      return value;
    }
  });
  return () => {
    assert.equal(calls,3*floats.length,path);
    assert.equal(seen.size,floats.length,path);
  };
}
