import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/in/private-field-rhs-non-object.js",{sha256:"aeb66cb46282cb360cc9b7762720fbc40dedc5dc41f0c9d34f86ba2b0c3eb67d",profile:"relationRhs",kind:"shift",probes:2}],
  ["test/language/expressions/in/private-field-rhs-unresolvable.js",{sha256:"4b49d91f663e17a674cd8ade5864b7666fbba96a7dd60bb82c4146439913c6cf",profile:"relationRhs",kind:"reference",probes:2}],
]);

function extra(ctx,row,spec) {
  const { path } = row;
  const events = [];
  const proto = ctx.Object.prototype;
  const expected = spec.kind === "shift" ? ctx.TypeError : ctx.ReferenceError;
  const helper = new Script("assert").runInContext(ctx,{timeout:1000});
  helper.notSameValue = function(a,b) {
    assert.notEqual(a,b,path);
    assert.equal(b,null,path);
    assert.equal(Object.getPrototypeOf(a),expected.prototype,path);
  };
  assert.equal("test262unresolvable" in ctx,false,path);
  assert.equal(Symbol.toPrimitive in proto,false,path);
  for (const key of ["valueOf","toString"]) {
    const method = proto[key];
    proto[key] = new Proxy(method,{
      apply(fn,self,args) {
        const result = Reflect.apply(fn,self,args);
        events.push([key,self,args.length,result]);
        return result;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(events.length,spec.kind === "shift" ? 2 : 0,path);
    if (events.length) {
      const receiver = events[0][1];
      assert.equal(events[0][0],"valueOf",path);
      assert.equal(events[0][2],0,path);
      assert.equal(events[0][3],receiver,path);
      assert.equal(events[1][0],"toString",path);
      assert.equal(events[1][1],receiver,path);
      assert.equal(events[1][2],0,path);
      assert.equal(events[1][3],"[object Object]",path);
      assert.equal(Object.getPrototypeOf(receiver),proto,path);
    }
  };
}

function install(ctx,row,mode,spec,source) {
  const { path } = row;
  const clean = noFailure(ctx,path);
  const expected = spec.kind === "shift" ? ctx.TypeError : ctx.ReferenceError;
  assert.equal("test262unresolvable" in ctx,false,path);
  let assertions = 0;
  let caught;
  ctx.assert.notSameValue = new Proxy(ctx.assert.notSameValue,{
    apply(fn,self,args) {
      assert.equal(assertions++,0,path);
      assert.equal(args.length,2,path);
      assert.equal(args[1],null,path);
      caught = args[0];
      assert.equal(Object.getPrototypeOf(caught),expected.prototype,path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(assertions++,1,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      return Reflect.apply(fn,self,args);
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(assertions,spec.probes,path);
    assert.equal("test262unresolvable" in ctx,false,path);
    assert.equal(new Script("caught").runInContext(ctx,{timeout:1000}),caught,path);
    instrument(row,mode,spec,source,other => extra(other,row,spec));
  };
}

export const relationRhs = makeObserver(cases,install);
