import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-in/return-from-catch.js",{"sha256":"8144bba59dfaee8f42ea989a5bfa9acd2bbb59267ab9915aec700fd7e5d3c15d","kind":"return-from-catch","probes":2}],
  ["test/language/statements/for-in/return-from-finally.js",{"sha256":"6dd369bd02efe8077ed0a59040ce467c3841a525679e2667c4fcc3249ea4b78a","kind":"return-from-finally","probes":2}],
  ["test/language/statements/for-in/return-from-try.js",{"sha256":"d4a0e3f06205f7486bd166b5a9b107e5392cfa227d93b2990474df7fa2b62ac6","kind":"return-from-try","probes":2}],
  ["test/language/statements/for-in/return.js",{"sha256":"9e36aed2a07f1b3c867fa71f5b2f5a917fb499e572a541fcba2d9899ba4a4ded","kind":"return","probes":2}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForInReturn,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"loop-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function monitorForInReturn(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const catchCase = spec.kind === "return-from-catch";
  let allocations = 0, poison = 0, count = 0;
  ctx.Error = new Proxy(inspect(ctx,"Error"),{
    construct(fn,args,newTarget) {
      assert.equal(ctx.i,0,path);
      assert.equal(count,0,path);
      assert.equal(args.length,0,path);
      allocations++;
      return Reflect.construct(fn,args,newTarget);
    }
  });
  ctx.$DONOTEVALUATE = new Proxy(ctx.$DONOTEVALUATE,{
    apply(fn,receiver,args) {
      poison++;
      return Reflect.apply(fn,receiver,args);
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      assert.ok(count < spec.probes,path);
      assert.equal(ctx.i,1,path);
      assert.equal(ctx.result,42,path);
      assert.equal(allocations,catchCase ? 1 : 0,path);
      assert.equal(poison,0,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],count === 0 ? 42 : 1,path);
      assert.equal(args[1],args[0],path);
      count++;
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,spec.probes,path);
    assert.equal(allocations,catchCase ? 1 : 0,path);
    assert.equal(poison,0,path);
    assert.equal(ctx.i,1,path);
    assert.equal(ctx.result,42,path);
    assert.equal(ctx.obj.name,"Luna",path);
    assert.deepEqual(Object.keys(ctx.obj),["name"],path);
    assert.ok(!Object.hasOwn(ctx,"x"),path);
  };
}
