// Observe only the second realm.
import assert from "node:assert/strict";
import { watchUsingTrials } from "./using-throw.mjs";

const scripts = new Map([
  ["test/language/statements/await-using/syntax/await-using-declaring-let-split-across-two-lines.js",["d08bff491861d3401c1d153d722f4a8622af634d5cf4df7df289c8a9f4eaa0c9",true,true]],
  ["test/language/statements/await-using/syntax/await-using-invalid-arraybindingpattern-does-not-break-element-access.js",["8e198086e21fc1054018bfc0ceeb8fde4f6cd1d3f4315fecf3ae72dc2b5b3d23",true,false]],
  ["test/language/statements/using/syntax/using-declaring-let-split-across-two-lines.js",["e23d60dbf186e74624f2438aef5227ea1cae4cf6f60fb9d2093e2b3be1b01cd3",false,true]],
  ["test/language/statements/using/syntax/using-invalid-arraybindingpattern-does-not-break-element-access.js",["fd999b0b24177f5b5dc31420b4771eab206d801c93f5744d7d6f381107ac2683",false,false]],
]);

export function usingSyntaxSite(path) {
  const spec = scripts.get(path);
  if (spec) return "usingSyntax"+(spec[2] ? "Sloppy" : "")+(spec[1] ? "Async" : "");
}

export function usingSyntaxMetadata(row,profile) {
  assert.equal(usingSyntaxSite(row.path),profile,row.path);
  assert.ok(scripts.has(row.path),row.path);
  const [digest,async,split] = scripts.get(row.path);
  assert.equal(row.sha256,digest,row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.features],
    ["positive",null,split ? ["sloppy"] : ["sloppy","strict"],["explicit-resource-management"]],row.path);
  assert.deepEqual(row.flags,[...(split ? ["noStrict"] : []),...(async ? ["async"] : [])],row.path);
  assert.deepEqual(row.includes,async ? ["asyncHelpers.js"] : [],row.path);
  assert.deepEqual(row.harness,async ? ["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"] :
    ["assert.js","sta.js"],row.path);
  return true;
}


export function monitorUsingSyntax(ctx,path,profile,mode) {
  assert.equal(usingSyntaxSite(path),profile,path);
  const [,async,split] = scripts.get(path);
  if (split) assert.equal(mode,"sloppy",path);
  const {watch,log} = watchUsingTrials(ctx,path,async);
  let array;
  if (split) {
    watch(ctx,"assert",(fn,self,args)=>{
      log.push("assert");
      assert.deepEqual(Array.from(args),[true],path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      return result;
    });
  } else if (async) {
    watch(ctx,"asyncTest",(fn,self,args)=>{
      array = ctx.using;
      assert.ok(Array.isArray(array),path);
      assert.equal(array.length,0,path);
      assert.equal(ctx.x,0,path);
      ctx.using = new Proxy(array,{get(target,key,receiver){
        log.push(["get",key]);
        return Reflect.get(target,key,receiver);
      }});
      return Reflect.apply(fn,self,args);
    });
  }
  return result => {
    assert.equal(result,async || split ? undefined : null,path);
    if (split) {
      assert.deepEqual(log,async ? ["begin","returned","assert","done"] : ["assert"],path);
      if (!async) {
        assert.equal(Object.hasOwn(ctx,"using"),true,path);
        assert.equal(ctx.using,undefined,path);
        assert.equal(typeof ctx.let,"string",path);
      } else {
        assert.equal(Object.hasOwn(ctx,"using"),false,path);
        assert.equal(Object.hasOwn(ctx,"let"),false,path);
      }
    } else {
      assert.equal(ctx.x,0,path);
      assert.ok(Array.isArray(ctx.using),path);
      if (async) {
        assert.deepEqual(log,["begin",["get","0"],"returned","done"],path);
        assert.equal(array.length,0,path);
        assert.equal(0 in array,false,path);
      } else {
        assert.equal(ctx.using.length,1,path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(ctx.using,"0"),{
          value:null,writable:true,enumerable:true,configurable:true
        },path);
      }
    }
  };
}
