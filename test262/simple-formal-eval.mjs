import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/function/name-eval-stricteval.js",{"sha256":"885250a51c27e1f192eb01a2342ad2973d919130f30dadde134eb1190a288ce1","kind":"namedEval","probes":1,"profile":"simpleFormalEval","dynamic":true}],
]);


const profiles = new Map([
  ["simpleFormalEval",{flags:["noStrict"],modes:["sloppy"]}]
]);
const {permitsEval,verifyEval,requireSource}=pinned(cases,profiles);
export {permitsEval,verifyEval};

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const {path}=row;
  assert.equal(mode,"sloppy",path);
  assert.equal(permitsEval(row,spec.profile),true,path);
  const intrinsic=ctx.eval;
  const target="_13_1_37_s";
  const proto=ctx.Object.prototype;
  const ctor=ctx.SyntaxError;
  let value, caught, guards=0, calls=0;
  assert.equal(Object.hasOwn(ctx,target),false,path);
  function preserved() {
    assert.equal(ctx.eval,intrinsic,path);
    const d=Object.getOwnPropertyDescriptor(ctx,target);
    assert.equal(d.value,value,path);
    assert.deepEqual([d.writable,d.enumerable,d.configurable],[true,true,false],path);
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.deepEqual(Reflect.ownKeys(value),[],path);
    assert.equal("x" in value,false,path);
  }
  ctx.assert.throws=new Proxy(ctx.assert.throws,{
    apply(fn,base,args) {
      assert.equal(base,ctx.assert,path);
      assert.equal(++guards,1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctor,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Function.prototype,path);
      value=ctx[target];
      preserved();
      const callback=new Proxy(args[1],{
        apply(inner,receiver,actual) {
          assert.equal(++calls,1,path);
          assert.equal(actual.length,0,path);
          try {
            return Reflect.apply(inner,receiver,actual);
          } catch (error) {
            preserved();
            assert.equal(Object.getPrototypeOf(error),ctor.prototype,path);
            assert.equal(error.constructor,ctor,path);
            caught=error;
            throw error;
          }
        }
      });
      const v=Reflect.apply(fn,base,[ctor,callback]);
      assert.equal(v,undefined,path);
      assert.ok(caught,path);
      return v;
    }
  });
  return out=>{
    assert.equal(out,undefined,path);
    assert.equal(guards,spec.probes,path);
    assert.equal(calls,1,path);
    assert.ok(caught,path);
    preserved();
  };
}

export const simpleFormalEval=makeObserver(cases,monitor);
