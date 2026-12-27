import assert from "node:assert/strict";

const cases = new Map([
  ["test/language/statements/for-of/arguments-mapped-aliasing.js",{"sha256":"9a56be1766a7d83940d36b118453c9b16f36c1d400513726cab237fde6a3ad67","innerStrict":false,"action":"aliasing","probes":4}],
  ["test/language/statements/for-of/arguments-mapped-mutation.js",{"sha256":"e9f3c2578e95de1890f8886fc0b36fa6f211cd7026be178feb819129d0cf0090","innerStrict":false,"action":"mutate","probes":4}],
  ["test/language/statements/for-of/arguments-mapped.js",{"sha256":"46f437d68e28231f80d2139dcd11c661257378bdb384905482f2a55c352c8e4a","innerStrict":false,"action":"inspect","probes":8}],
  ["test/language/statements/for-of/arguments-unmapped-aliasing.js",{"sha256":"62dbb98a337de337109fa6ca5df61c24307ed9d64a8117f04c57ce6f6e031635","innerStrict":true,"action":"aliasing","probes":4}],
  ["test/language/statements/for-of/arguments-unmapped-mutation.js",{"sha256":"82a532148743657ad22fa88c153fe6b4720eca117112f5c343f91b06a529fae9","innerStrict":true,"action":"mutate","probes":4}],
  ["test/language/statements/for-of/arguments-unmapped.js",{"sha256":"0f94cf4c2a4b8c1235748483e3d115320110c2b2bc293d8bd027df2e1463c58f","innerStrict":true,"action":"inspect","probes":8}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForOfArguments,
};

function monitorForOfArguments(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(spec,cases.get(path),path);
  assert.equal(mode,"sloppy",path);
  const { innerStrict,action,probes } = spec;
  const values = action === "inspect" ? [0,"a",true,false,null,undefined,NaN] :
                 action === "mutate"  ? [1,4,6] :
                 innerStrict ? [1,2,3] : [1,3,1];
  let count = 0;
  let queue;
  function globals() {
    if (action !== "inspect") {
      assert.equal(ctx.expected,queue,path);
      assert.deepEqual(Array.from(queue),values,path);
    }
    for (const name of ["a","b","c","arguments","value"]) {
      assert.ok(!Object.hasOwn(ctx,name),path);
    }
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const ret = Reflect.apply(fn,receiver,args);
      assert.equal(ret,undefined,path);
      if (count === 0 && action !== "inspect") queue = ctx.expected;
      globals();
      assert.equal(ctx.i,count,path);
      assert.ok(count < probes,path);
      const last = count === values.length;
      const value = last ? values.length : values[count];
      const message = last ? "Visits all arguments" : "argument at index " + count;
      assert.deepEqual(Array.from(args),[value,value,message],path);
      count++;
      return ret;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,probes,path);
    assert.equal(ctx.i,values.length,path);
    globals();
  };
}
