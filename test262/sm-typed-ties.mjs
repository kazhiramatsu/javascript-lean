import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/sort_compare_nan.js",{"sha256":"93110bad6dc3eae269c9e83b90e30a4cc5a53c3155b9db9e3ec64f9ae1246c77","kind":"ties","probes":4,"profile":"smTypedTies","calls":2}],
]);


// Do not impose an implementation-defined ordering or number of comparisons.
// If a sort makes no calls, exercise its original constant arrow after the Script.
export const smTypedTies = makeObserver(cases,(ctx,{path},mode,spec) => {
  const prototype = Object.getPrototypeOf(ctx.Int32Array.prototype);
  const views = [], callbacks = [];
  const expected = [0,NaN];
  let assertions = 0;
  function checkView(ta) {
    assert.equal(Object.getPrototypeOf(ta),ctx.Int32Array.prototype,path);
    assert.equal(ta.length,2,path);
    assert.equal(ta.byteOffset,0,path);
    assert.equal(ta.buffer.byteLength,8,path);
    assert.equal(ta[0],0,path);
    assert.equal(ta[1],1,path);
  }
  prototype.sort = new Proxy(prototype.sort,{
    apply(fn,ta,args) {
      const i = views.length;
      assert.ok(i < 2,path);
      assert.equal(assertions,2*i,path);
      checkView(ta);
      assert.equal(args.length,1,path);
      const cb = args[0];
      assert.equal(typeof cb,"function",path);
      assert.equal(cb.length,0,path);
      assert.equal(Object.hasOwn(cb,"prototype"),false,path);
      const observer = new Proxy(cb,{
        apply(arrow,that,values) {
          assert.equal(that,undefined,path);
          assert.equal(values.length,2,path);
          for (const x of values) assert.ok(Object.is(x,0) || x === 1,path);
          const answer = Reflect.apply(arrow,that,values);
          assert.equal(answer,expected[i],path);
          return answer;
        }
      });
      const output = Reflect.apply(fn,ta,[observer]);
      assert.equal(output,ta,path);
      checkView(ta);
      views.push(ta);
      callbacks.push(cb);
      return output;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,that,args) {
      assert.equal(views.length,1+Math.floor(assertions/2),path);
      assert.deepEqual([...args],[assertions%2,assertions%2],path);
      assertions++;
      return Reflect.apply(fn,that,args);
    }
  });
  return output => {
    assert.equal(output,undefined,path);
    assert.equal(assertions,spec.probes,path);
    assert.equal(views.length,spec.calls,path);
    assert.notEqual(views[0],views[1],path);
    assert.notEqual(views[0].buffer,views[1].buffer,path);
    assert.notEqual(callbacks[0],callbacks[1],path);
    const bound = new Script("[ta,tb]").runInContext(ctx,{ timeout:500 });
    for (const i of [0,1]) {
      assert.equal(bound[i],views[i],path);
      for (const a of [0,1]) for (const b of [0,1]) {
        assert.equal(Reflect.apply(callbacks[i],undefined,[a,b]),expected[i],path);
      }
      checkView(views[i]);
    }
  };
});
