import assert from "node:assert/strict";

// Re-run only in a fresh throwaway context after the pristine run.
// Each pair records the class requested by assert.throws and the
// class thrown by its thunk. The outer outcome is kept separate.
export function traceIteratorProposalAssertions(
  {ctx,script,label,present,method},
  {caught,outcome,message}
) {
  const original=Object.getOwnPropertyDescriptor(ctx.assert,"throws");
  assert.equal(typeof original?.value,"function",label);
  const owner=ctx.Iterator.prototype;
  assert.equal(Object.hasOwn(owner,method),present,label);
  assert.equal(typeof owner[method],present?"function":"undefined",label);
  const calls=[];
  let completed=false,failure;
  try {
    Object.defineProperty(ctx.assert,"throws",{...original,value:new Proxy(original.value,{
      apply(fn,self,args) {
        assert.equal(self,ctx.assert,label);
        assert.ok(args.length===2||args.length===3,label);
        const call={expected:args[0],runs:0,threw:false};
        calls.push(call);
        const body=new Proxy(args[1],{
          apply(callback,receiver,argv) {
            call.runs++;
            try {return Reflect.apply(callback,receiver,argv);}
            catch (e) {call.threw=true; call.error=e; throw e;}
          }
        });
        return Reflect.apply(fn,self,[args[0],body,...args.slice(2)]);
      }
    })});
    try {script.runInContext(ctx,{timeout:1000}); completed=true;}
    catch (e) {failure=e;}
  } finally {
    Object.defineProperty(ctx.assert,"throws",original);
  }
  const constructor=name=>{
    assert.ok(["TypeError","RangeError","Test262Error"].includes(name),label);
    assert.equal(typeof ctx[name],"function",label);
    return ctx[name];
  };
  assert.equal(calls.length,caught.length,label);
  for (const [i,[wanted,actual]] of caught.entries()) {
    const call=calls[i];
    assert.equal(call.expected,constructor(wanted),label);
    assert.equal(call.runs,1,label);
    assert.equal(call.threw,actual!==null,label);
    if (actual!==null) assert.equal(Object.getPrototypeOf(call.error),constructor(actual).prototype,label);
  }
  assert.equal(completed,outcome==="normal",label);
  if (!completed) {
    assert.equal(Object.getPrototypeOf(failure),constructor(outcome).prototype,label);
    if (message!==undefined) assert.equal(failure.message,message,label);
  } else assert.equal(message,undefined,label);
}

export function firstExpectation(method,check,present) {
  if (check!=="this-non-callable-next"||!["includes","chunks","windows"].includes(method)) return;
  if (!present && method!=="includes") return {caught:[],outcome:"TypeError"};
  return {caught:[["TypeError","TypeError"]],outcome:"normal"};
}
