import assert from "node:assert/strict";

// Instrument only the additional realm. Retain the very object thrown
// inside each callback and rethrow it through the original assertion.
export function traceThrows(ctx,before) {
  const errors = [];
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(target,receiver,args) {
      const [expected,fn,...rest] = args;
      const close = before?.(errors.length);
      let count = 0;
      const wrapped = new Proxy(fn,{
        apply(f,r,vals) {
          assert.equal(++count,1);
          try { return Reflect.apply(f,r,vals); }
          catch (e) {
            errors.push(e);
            throw e;
          }
        },
      });
      const result = Reflect.apply(target,receiver,[expected,wrapped,...rest]);
      assert.equal(count,1);
      assert.equal(errors.at(-1).constructor,expected);
      close?.(errors.at(-1));
      return result;
    },
  });
  return expected => {
    assert.equal(errors.length,expected.length);
    for (const [i,ctor] of expected.entries()) assert.equal(errors[i].constructor,ctor);
    return errors;
  };
}
