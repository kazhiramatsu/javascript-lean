import assert from "node:assert/strict";

// First observe the unmodified run. A separate run records the actual
// receiver before the native method has a chance to read source or flags.
export function detached(ctx,path) {
  assert.ok(Object.isExtensible(ctx),path);
  for (const key of ["source","flags","toString"]) assert.ok(!Object.hasOwn(ctx,key),path);
  assert.equal(ctx.toString,ctx.Object.prototype.toString,path);
  const method = ctx.RegExp.prototype.toString;
  return (script,other) => {
    assert.notEqual(ctx,other,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(ctx,"toString"),
      {value:method,writable:true,enumerable:true,configurable:false},path);
    const getters = ["source","flags"].map(key => {
      const d = Object.getOwnPropertyDescriptor(ctx,key);
      assert.equal(typeof d?.get,"function",path);
      assert.deepEqual(d,{get:d.get,set:undefined,enumerable:false,configurable:false},path);
      return d.get;
    });
    assert.notEqual(getters[0],getters[1],path);
    const owner = other.RegExp.prototype;
    const original = Object.getOwnPropertyDescriptor(owner,"toString");
    const calls = [];
    const value = new Proxy(original.value,{apply(fn,self,args) {
      const event = {self,args};
      calls.push(event);
      try { return Reflect.apply(fn,self,args); }
      catch (e) { event.error = e; throw e; }
    }});
    Object.defineProperty(owner,"toString",{...original,value});
    try {
      script.runInContext(other,{timeout:1000});
      assert.equal(calls.length,1,path);
      assert.equal(calls[0].self,undefined,path);
      assert.equal(calls[0].args.length,0,path);
      assert.equal(calls[0].error?.constructor,other.TypeError,path);
    } finally {
      Object.defineProperty(owner,"toString",original);
    }
  };
}
