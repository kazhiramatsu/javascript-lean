import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const path = "test/staging/sm/Function/Function-with-eval.js";
const profile = "functionEvalDeclaration";
const spec = Object.freeze({
  profile, dynamic:true,
  sha256:"29cf5739e4f4595938cb595115f36a96a7a53c461ddd5c49b4a85a8134fb4a49"
});
const cases = new Map([[path,spec]]);
const gate = pinned(cases,new Map([[profile,{
  flags:[], modes:["sloppy","strict"], includes:[]
}]]));

export function verifyEval(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),true,row.path);
  return true;
}

// The eval argument is the sole literal in each generated body.
// Direct eval is never replaced, even in the auxiliary realm.
const declarations = ["var foo = 915805", "function foo() {return 915805;}"];
const bodies = declarations.map(text => "eval('" + text + "');return foo;");

function checks(ctx) {
  const direct = ctx.eval;
  const constructor = ctx.Function;
  assert.equal("foo" in ctx,false,path);
  assert.equal("anonymous" in ctx,false,path);
  const finish = sameChecks(ctx,path,[[915805,915805],[915805,915805]]);
  return result => {
    finish(result);
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,direct,path);
    assert.equal(ctx.Function,constructor,path);
    assert.equal("foo" in ctx,false,path);
    assert.equal("anonymous" in ctx,false,path);
  };
}

export const functionEvalDeclaration = makeObserver(cases,(ctx,row,mode,site,source) => {
  gate.requireSource(row,site,source);
  gate.trace(row,mode,site,source,other => {
    let constructed = 0;
    let applied = 0;
    other.Function = new Proxy(other.Function,{
      apply() { assert.fail(path); },
      construct(target,args) {
        const index = constructed++;
        assert.ok(index < bodies.length,path);
        assert.deepEqual(Array.from(args),[bodies[index]],path);
        const outer = Reflect.construct(target,args,target);
        assert.equal(outer.name,"anonymous",path);
        assert.equal(outer.length,0,path);
        return new Proxy(outer,{
          apply(fn,self,values) {
            assert.equal(applied++,index,path);
            assert.equal(values.length,0,path);
            const value = Reflect.apply(fn,self,values);
            if (index === 0) {
              assert.equal(value,915805,path);
            } else {
              assert.equal(typeof value,"function",path);
              assert.equal(value.name,"foo",path);
              assert.equal(value.length,0,path);
              assert.equal(Object.getPrototypeOf(value),target.prototype,path);
            }
            return value;
          }
        });
      }
    });
    const finish = checks(other);
    return result => {
      finish(result);
      assert.equal(constructed,bodies.length,path);
      assert.equal(applied,bodies.length,path);
    };
  });
  return checks(ctx);
});
