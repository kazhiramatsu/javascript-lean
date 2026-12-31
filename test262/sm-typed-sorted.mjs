import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { typedSlots } from "./sm-typed-set.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/sort_sorted.js",{"sha256":"ff1d856544ad3f8f242e1e42ca7270adf6a3d187dc2e39e091a30e8728db53d7","kind":"sorted","probes":65280,"profile":"smTypedSorted","calls":512}],
]);

export const smTypedSorted = makeObserver(cases,(ctx,{path},mode,spec) => {
  const ctor = ctx.Int32Array;
  const { proto,original,state } = typedSlots(ctx,path,ctor);
  const seen = new Set();
  const arrays = new Set();
  const buffers = new Set();
  let row;
  let checked = 0;
  const validate = (r,after) => {
    state(r.view,r.buffer,r.n,false);
    for (let j=0;j<r.n;j++) {
      const expected = after || !r.down ? j+1 : r.n-j;
      assert.equal(r.view[j],expected,path);
    }
  };
  ctx.Int32Array = new Proxy(ctor,{
    construct(fn,args,target) {
      assert.equal(row,undefined,path);
      assert.equal(target,ctx.Int32Array,path);
      const ordinal = arrays.size;
      assert.ok(ordinal < spec.calls,path);
      const n = ordinal % 256;
      assert.deepEqual([...args],[n],path);
      assert.equal(ctx.i,n,path);
      const view = Reflect.construct(fn,args,target);
      const buffer = original(view);
      assert.equal(arrays.has(view),false,path);
      assert.equal(buffers.has(buffer),false,path);
      arrays.add(view);
      buffers.add(buffer);
      state(view,buffer,n,false);
      row = { view,buffer,n,down:ordinal >= 256,sorted:false,index:0 };
      return view;
    },
  });
  proto.sort = new Proxy(proto.sort,{
    apply(fn,self,args) {
      assert.equal(self,row.view,path);
      assert.equal(row.sorted,false,path);
      assert.equal(args.length,1,path);
      const [cmp] = args;
      assert.equal(typeof cmp,"function",path);
      assert.equal(cmp.length,2,path);
      assert.equal(seen.has(cmp),false,path);
      seen.add(cmp);
      validate(row,false);
      const { n } = row;
      // The call sequence is intentionally unconstrained. Check every
      // observed comparison and its result against the exact integer model.
      const observed = new Proxy(cmp,{
        apply(compare,receiver,pair) {
          const [a,b] = pair;
          if (receiver !== undefined || pair.length !== 2 ||
              !Number.isInteger(a) || !Number.isInteger(b) ||
              a < 1 || a > n || b < 1 || b > n) assert.fail(path);
          const result = Reflect.apply(compare,receiver,pair);
          if (!Object.is(result,a-b)) assert.fail(path);
          return result;
        },
      });
      const result = Reflect.apply(fn,self,[observed]);
      assert.equal(result,self,path);
      validate(row,true);
      row.sorted = true;
      if (n === 0) row = undefined;
      return result;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.ok(row?.sorted,path);
      const { n,index,view } = row;
      assert.ok(index < n,path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],index+1,path);
      assert.equal(args[1],view[index],path);
      assert.equal(args[2],`Mismatch at index=${index}, length=${n}`,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      checked++;
      if (++row.index === n) row = undefined;
      return result;
    },
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.i,256,path);
    assert.equal(row,undefined,path);
    assert.equal(seen.size,spec.calls,path);
    assert.equal(arrays.size,spec.calls,path);
    assert.equal(buffers.size,spec.calls,path);
    assert.equal(checked,spec.probes,path);
  };
});
