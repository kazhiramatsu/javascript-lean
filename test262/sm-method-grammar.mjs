import assert from "node:assert/strict";

// Call on a digest-checked, disposable realm. The original helper uses
// the Function intrinsic as a plain call with a single source argument.
export function constructorErrors(ctx,path,source,total) {
  const spellings = Array.from(source.matchAll(/^syntaxError\("([^"\\\r\n]+)"\);$/gm),m=>m[1]);
  assert.equal(spellings.length,total,path);
  const F = ctx.Function;
  let count = 0, armed = false;
  const seen = new Set();
  ctx.Function = new Proxy(F,{
    apply(fn,self,args) {
      assert.equal(armed,true,path);
      assert.equal(args.length,1,path);
      assert.ok(count < total,path);
      assert.equal(args[0],spellings[count],path);
      armed = false;
      try {
        Reflect.apply(fn,self,args);
      } catch (e) {
        assert.equal(e.constructor,ctx.SyntaxError,path);
        assert.equal(Object.getPrototypeOf(e),ctx.SyntaxError.prototype,path);
        assert.ok(!seen.has(e),path);
        seen.add(e);
        count++;
        throw e;
      }
      assert.fail(path);
    },
    construct() { assert.fail(path); }
  });
  return {
    arm() {
      assert.equal(armed,false,path);
      assert.ok(count < total,path);
      armed = true;
    },
    count() { return count; },
    finish() {
      ctx.Function = F;
      assert.equal(armed,false,path);
      assert.equal(count,total,path);
      assert.equal(seen.size,total,path);
    }
  };
}
