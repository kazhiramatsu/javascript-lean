import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { bindings, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/AsyncGenerators/for-await-of-error.js",{"sha256":"5ebff950f9082c403313efe3f4260d0236a4abf69e1b452caed097b25c76670b","kind":"double","probes":2,"profile":"smEvalSyntax","bug":1391519,"summary":"for-await-of outside of async function should provide better error","labels":["for await (... of ...) is only valid in","missing ( after for"],"dynamic":true}],
  ["test/staging/sm/async-functions/await-error.js",{"sha256":"b57c26d9cfcd7cc0079065da5890b6b10f98f7888012dabcd9e62769fb82832b","kind":"await","probes":1,"profile":"smEvalSyntax","bug":null,"summary":null,"labels":[null],"dynamic":true}],
  ["test/staging/sm/generators/yield-error.js",{"sha256":"13350eed25afb1556616a8f7116f370acf5b36cc3c0dc653926adda6df2c8074","kind":"yield","probes":3,"profile":"smEvalSyntax","bug":1384299,"summary":"yield outside of generators should provide better error","labels":["yield expression is only valid in generators","yield expression is only valid in generators","yield expression is only valid in generators"],"dynamic":true}],
]);

const permitted=pinned(cases,new Map([["smEvalSyntax",{flags:[],modes:["sloppy","strict"]}]]));
export const permitsEval=(row,profile)=>row.features?.length===0 && permitted.permitsEval(row,profile);
export function verifyEval(row,profile,harness) {
  if (profile!=="smEvalSyntax") return false;
  assert.deepEqual(row.features,[],row.path);
  return permitted.verifyEval(row,profile,harness);
}

// Do not replace eval. The original reference must remain direct at every
// direct call site. The callback Proxy forwards its receiver and arguments.
export function traceSyntaxErrors(ctx,path,labels) {
  const calls=[];
  const original=ctx.assert.throws;
  const SyntaxError=ctx.SyntaxError;
  ctx.assert.throws=new Proxy(original,{
    apply(fn,self,args) {
      const record={expected:args[0],arity:args.length,label:args[2],visits:0};
      calls.push(record);
      const inputs=[...args];
      inputs[1]=new Proxy(args[1],{
        apply(callback,receiver,params) {
          record.visits++;
          record.receiver=receiver;
          record.args=params.length;
          try { return Reflect.apply(callback,receiver,params); }
          catch (error) { record.error=error; throw error; }
        }
      });
      record.result=Reflect.apply(fn,self,inputs);
      return record.result;
    }
  });
  return ()=>{
    ctx.assert.throws=original;
    assert.equal(calls.length,labels.length,path);
    const errors=new Set();
    for (const [i,c] of calls.entries()) {
      assert.equal(c.expected,SyntaxError,path);
      assert.equal(c.visits,1,path);
      assert.equal(c.receiver,undefined,path);
      assert.equal(c.args,0,path);
      assert.equal(c.arity,labels[i]===null?2:3,path);
      assert.equal(c.label,labels[i]===null?undefined:labels[i],path);
      assert.equal(c.result,undefined,path);
      assert.equal(Object.getPrototypeOf(c.error),SyntaxError.prototype,path);
      assert.equal(c.error.constructor,SyntaxError,path);
      errors.add(c.error);
    }
    assert.equal(errors.size,calls.length,path);
  };
}

function complete(ctx,path,spec) {
  const names=["BUGNUMBER","summary"];
  const values=spec.bug===null?new Map():new Map([["BUGNUMBER",spec.bug],["summary",spec.summary]]);
  const init=ctx.eval;
  for (const x of names) assert.equal(x in ctx,false,path);
  return result=>{
    assert.equal(result,undefined,path);
    bindings(ctx,path,names,values);
    assert.equal(ctx.eval,init,path);
    assert.equal("f" in ctx,false,path);
    assert.equal("x" in ctx,false,path);
  };
}

export const smEvalSyntax=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  permitted.requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),row.path);
  const finish=complete(ctx,row.path,spec);
  return result=>{
    finish(result);
    permitted.trace(row,mode,spec,source,fresh=>{
      const done=complete(fresh,row.path,spec);
      const errors=traceSyntaxErrors(fresh,row.path,spec.labels);
      return answer=>{done(answer); errors();};
    });
  };
});
