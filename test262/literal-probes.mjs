import assert from "node:assert/strict";

// Observe synchronous Scripts whose test bodies never catch a failing
// harness assertion. Keep the harness function and the expected class
// identity intact and inspect individual argument values across realms.
export function literalProbes(ctx,path) {
  const log = [];
  function observe(target,key) {
    return new Proxy(target,{
      apply(fn,self,args) {
        const event = { key, args: [...args], failures: [] };
        log.push(event);
        if (key === "throws") {
          args[1] = new Proxy(args[1],{
            apply(callback,receiver,params) {
              try { return Reflect.apply(callback,receiver,params); }
              catch (e) { event.failures.push(e); throw e; }
            }
          });
        }
        const value = Reflect.apply(fn,self,args);
        assert.equal(value,undefined,path);
        return value;
      }
    });
  }
  for (const name of ["sameValue","throws"]) {
    ctx.assert[name] = observe(ctx.assert[name],name);
  }
  ctx.assert = observe(ctx.assert,"assert");
  let pos = 0;
  function take(key) {
    const e = log[pos++];
    assert.equal(e?.key,key,path);
    return e;
  }
  function values(key,expected) {
    const { args } = take(key);
    assert.equal(args.length,expected.length,path);
    for (let i=0;i<expected.length;i++) assert.equal(args[i],expected[i],path);
  }
  return {
    same(x,...messages) { values("sameValue",[x,x,...messages]); },
    truth(...messages) { values("assert",[true,...messages]); },
    throws(ErrorClass,...messages) {
      const { args,failures } = take("throws");
      assert.equal(args.length,2+messages.length,path);
      assert.equal(args[0],ErrorClass,path);
      assert.equal(typeof args[1],"function",path);
      for (let i=0;i<messages.length;i++) assert.equal(args[i+2],messages[i],path);
      assert.equal(failures.length,1,path);
      assert.equal(Object.getPrototypeOf(failures[0]),ErrorClass.prototype,path);
    },
    finish(total) {
      assert.equal(log.length,total,path);
      assert.equal(pos,total,path);
    }
  };
}
