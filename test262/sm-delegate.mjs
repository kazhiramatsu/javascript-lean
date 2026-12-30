import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/generators/delegating-yield-1.js",{"sha256":"5691cedcab49e2c9618ad8af471e2d795c93830d2f0af5ba0f30714727860526","kind":"basic","probes":2,"profile":"smDelegate"}],
  ["test/staging/sm/generators/delegating-yield-5.js",{"sha256":"83db008d01fddf7b366ff130dba78f687a0034b37f4ee3ff664bd290b33e4097","kind":"nested","probes":2,"profile":"smDelegate"}],
  ["test/staging/sm/generators/delegating-yield-7.js",{"sha256":"7e864d96f6c41b6fc5a594f525d606170b700ac3580a40ef1e76699bb2ca7a13","kind":"proxy","probes":2,"profile":"smDelegate"}],
  ["test/staging/sm/generators/delegating-yield-8.js",{"sha256":"2b5c7e17f4df6d5959b8a371ffd97d1ea59fd75b9a4a1ef65a0293a003ddc71e","kind":"before","probes":1,"profile":"smDelegate"}],
  ["test/staging/sm/generators/delegating-yield-9.js",{"sha256":"06dd0f9b9f32a6662439494250e96c14bb3f7a1c45a48a224761e9cea18794d2","kind":"returned","probes":1,"profile":"smDelegate"}],
  ["test/staging/sm/generators/delegating-yield-11.js",{"sha256":"94e241619a41aa557f3a47371afd987f0965e10d9ae21c27bfe7505b0fb0d5af","kind":"argument","probes":1,"profile":"smDelegate"}],
  ["test/staging/sm/generators/delegating-yield-6.js",{"sha256":"22b66a8ad7581ebed62db480d6ee57a511a1db46cf994f12157cbc845904524d","kind":"getter","probes":3,"profile":"smDelegate"}],
]);

export const smDelegate=makeObserver(cases,(ctx,{path},mode,{kind,probes})=>{
  const plain=ctx.Object.prototype;
  const array=ctx.Array.prototype;
  const log="indndndndndndv";
  const same=sameChecks(ctx,path,kind==="getter"?[[log,log],[log,log]]:[]);
  let calls=0;
  function cell(x,value,done) {
    assert.equal(Object.getPrototypeOf(x),plain,path);
    assert.deepEqual(Reflect.ownKeys(x),done===undefined?["value"]:["value","done"],path);
    for(const key of Reflect.ownKeys(x)) {
      const d=Object.getOwnPropertyDescriptor(x,key);
      assert.ok(d.writable&&d.enumerable&&d.configurable,path);
      assert.equal(d.value,key==="value"?value:done,path);
    }
  }
  function list(x,values,done) {
    assert.equal(Object.getPrototypeOf(x),array,path);
    assert.equal(x.length,values.length,path);
    for(let i=0;i<values.length;i++) cell(x[i],values[i],i===values.length-1?true:done);
  }
  ctx.assert.deepEqual=new Proxy(ctx.assert.deepEqual,{
    apply(fn,receiver,args) {
      assert.equal(receiver,ctx.assert,path);
      assert.equal(args.length,2,path);
      const [a,b]=args;
      assert.notEqual(a,b,path);
      switch(kind) {
        case "basic": case "nested": case "proxy":
          assert.equal(a,ctx.expected,path);
          for(const x of args) list(x,[1,34],undefined);
          assert.equal(a[0],b[0],path);
          assert.equal(a[1]===b[1],calls===0,path);
          break;
        case "before": case "returned": {
          const items=kind==="before"?[3,2,1,1,2,1,1,34]:Array(8).fill(34);
          assert.equal(kind==="before"?a:b,ctx.expected,path);
          for(const x of args) {
            list(x,items,false);
            assert.equal(new Set(x).size,x.length,path);
          }
          break;
        }
        case "getter":
          assert.equal(ctx.log,log,path);
          for(const x of args) cell(x,undefined,true);
          break;
        case "argument":
          for(const x of args) cell(x,42,true);
          break;
        default: assert.fail(path);
      }
      const output=Reflect.apply(fn,receiver,args);
      assert.equal(output,undefined,path);
      calls++;
      return output;
    }
  });
  return result=>{
    same();
    assert.equal(result,undefined,path);
    assert.equal(calls+(kind==="getter"?2:0),probes,path);
    if(kind==="getter") assert.equal(ctx.log,log,path);
  };
});
