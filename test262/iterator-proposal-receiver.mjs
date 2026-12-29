import assert from "node:assert/strict";

// All scripts catch two TypeErrors both before and after installation.
// Observe a second disposable realm after the pristine run. Its poisoned
// Number.prototype.next is non-configurable by design.
export function traceIteratorProposalReceiver({ctx,script,label,present,method,check}) {
  assert.equal(check,"this-non-object",label);
  assert.ok(["includes","chunks","windows"].includes(method),label);
  const owner=ctx.Iterator.prototype;
  const number=ctx.Number.prototype;
  const member=Object.getOwnPropertyDescriptor(owner,method);
  const throws=Object.getOwnPropertyDescriptor(ctx.assert,"throws");
  const errors=new Set(),calls=[];
  assert.equal("next" in number,false,label);
  assert.equal(Boolean(member),present,label);
  try {
    if (present) {
      Object.defineProperty(owner,method,{...member,value:new Proxy(member.value,{
        apply(fn,receiver,args) {
          calls.push([receiver,...args]);
          return Reflect.apply(fn,receiver,args);
        }
      })});
    }
    Object.defineProperty(ctx.assert,"throws",{...throws,value:new Proxy(throws.value,{
      apply(fn,self,args) {
        assert.equal(self,ctx.assert,label);
        assert.equal(args.length,2,label);
        assert.equal(args[0],ctx.TypeError,label);
        const before=errors.size;
        assert.equal("next" in number,before===1,label);
        const thunk=new Proxy(args[1],{
          apply(body,receiver,params) {
            try {return Reflect.apply(body,receiver,params);}
            catch (e) {
              assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,label);
              errors.add(e);
              throw e;
            }
          }
        });
        const ret=Reflect.apply(fn,self,[args[0],thunk]);
        assert.equal(errors.size,before+1,label);
        return ret;
      }
    })});
    script.runInContext(ctx,{timeout:1000});
    assert.equal(errors.size,2,label);
    const arg=method==="includes"?0:1;
    assert.deepEqual(calls,present?[[null,arg],[0,arg]]:[],label);
    const d=Object.getOwnPropertyDescriptor(number,"next");
    assert.equal(typeof d?.get,"function",label);
    assert.equal(d.set,undefined,label);
    assert.equal(d.enumerable,false,label);
    assert.equal(d.configurable,false,label);
    assert.throws(()=>Reflect.get(number,"next",0),
      e=>Object.getPrototypeOf(e)===ctx.Test262Error.prototype,label);
  } finally {
    Object.defineProperty(ctx.assert,"throws",throws);
    if (member) Object.defineProperty(owner,method,member);
  }
}
