import assert from "node:assert/strict";
import { Script } from "node:vm";

// A second, isolated observation. The common observer runs the pristine
// script and verifies the intrinsic descriptor before calling this hook.
const noCoerce = new Map([
  ["chunks/chunkSize-not-a-number",13],
  ["windows/windowSize-not-a-number",13],
  ["windows/undersized-invalid",8],
  ["chunks/chunkSize-no-coercion",2],
  ["windows/windowSize-no-coercion",2],
]);

export const noCoerceCase = (method,check) => noCoerce.has(method+"/"+check);

export function traceIteratorProposalCatches({ctx,script,label,present,method,check}) {
  const count=noCoerce.get(method+"/"+check);
  assert.ok(count,label);
  const options={timeout:1000};
  const proto=new Script("Object.getPrototypeOf(function*(){}).prototype").runInContext(ctx,options);
  const getIterator=new Script("iterator");
  const errors=new Set(), returned=[], results=new Set(), restore=[];
  function trap(obj,name,apply) {
    const d=Object.getOwnPropertyDescriptor(obj,name);
    assert.equal(typeof d?.value,"function",label);
    Object.defineProperty(obj,name,{...d,value:new Proxy(d.value,{apply})});
    restore.push(()=>Object.defineProperty(obj,name,d));
  }
  try {
    trap(proto,"return",(fn,self,args)=>{
      assert.equal(args.length,0,label);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result.done,true,label);
      assert.equal(result.value,undefined,label);
      returned.push(self);
      results.add(result);
      return result;
    });
    trap(ctx.assert,"throws",(fn,self,args)=>{
      assert.equal(self,ctx.assert,label);
      assert.equal(args.length,2,label);
      assert.equal(args[0],ctx.TypeError,label);
      const previous=errors.size;
      const body=new Proxy(args[1],{
        apply(callback,receiver,argv) {
          try {return Reflect.apply(callback,receiver,argv);}
          catch (e) {
            assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,label);
            errors.add(e);
            throw e;
          }
        }
      });
      const answer=Reflect.apply(fn,self,[args[0],body]);
      assert.equal(errors.size,previous+1,label);
      assert.equal(returned.length,present?errors.size:0,label);
      return answer;
    });
    script.runInContext(ctx,options);
    const iterator=getIterator.runInContext(ctx,options);
    assert.equal(Object.getPrototypeOf(Object.getPrototypeOf(iterator)),proto,label);
    assert.equal(iterator[method],ctx.Iterator.prototype[method],label);
    assert.equal(typeof iterator[method],present?"function":"undefined",label);
    assert.equal(errors.size,count,label);
    assert.equal(returned.length,present?count:0,label);
    assert.equal(results.size,returned.length,label);
    for (const receiver of returned) assert.equal(receiver,iterator,label);
  } finally {
    for (const undo of restore.reverse()) undo();
  }
}
