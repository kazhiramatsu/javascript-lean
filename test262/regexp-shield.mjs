import assert from "node:assert/strict";

const source = "test/built-ins/RegExp/prototype/Symbol.replace/poisoned-stdlib.js";
const hash = "4da58b5359d5c9319f60d3ba27df2f8ed63dd6b9e41a5c9ad0b78a90ac5bc993";

// Inspect descriptors from the host. Never call helpers in a realm
// whose iterator, apply, push and string methods were just deleted.
export function observeShield(ctx,row) {
  const {path} = row;
  assert.equal(path,source);
  assert.equal(row.sha256,hash,path);
  const array = ctx.Array.prototype, fn = ctx.Function.prototype, string = ctx.String.prototype;
  const methods = [
    [array,Array.prototype,["concat","push",Symbol.iterator]],
    [fn,Function.prototype,["apply"]],
    [string,String.prototype,["charAt","charCodeAt","indexOf","slice","substring"]],
  ];
  for (const [object,host,keys] of methods) {
    assert.notEqual(object,host,path);
    for (const key of keys) {
      const d = Object.getOwnPropertyDescriptor(object,key);
      assert.ok(d?.configurable && typeof d.value === "function",path);
    }
  }
  assert.equal(array.length,0,path);
  return result => {
    assert.equal(result,undefined,path);
    for (const [object,host,keys] of methods) for (const key of keys) {
      assert.equal(Object.hasOwn(object,key),false,path);
      assert.equal(typeof Object.getOwnPropertyDescriptor(host,key).value,"function",path);
    }
    assert.deepEqual(Object.getOwnPropertyDescriptor(array,"length"),
      {value:5,writable:true,enumerable:false,configurable:false},path);
    const handlers = new Set();
    for (let i = 0; i < 5; ++i) {
      const d = Object.getOwnPropertyDescriptor(array,i);
      assert.ok(d && !d.enumerable && !d.configurable && !("value" in d),path);
      for (const f of [d.get,d.set]) {
        assert.equal(typeof f,"function",path);
        assert.equal(Object.getPrototypeOf(f),fn,path);
        handlers.add(f);
      }
    }
    assert.equal(handlers.size,10,path);
    assert.equal(ctx.str,"1a2",path);
    assert.equal(Object.getPrototypeOf(ctx.replacer),fn,path);
  };
}
