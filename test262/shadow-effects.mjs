import assert from "node:assert/strict";
import { traceHarness } from "./shadow-trace.mjs";
import { traceThrows } from "./shadow-throws.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-arguments-are-wrapped-into-the-inner-realm-extended.js",{"sha256":"d8df6b09205524d0f48f75f6b2201f452c3a6430ab9a71b765229e0276ad5aff","kind":"fresh","probes":2,"profile":"shadowEffects","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-arguments-are-wrapped-into-the-inner-realm.js",{"sha256":"d8d0b10fb9811bd116e228bd501c1a1d7a626faaa0b6fba2d7738db523c80f69","kind":"sum","probes":2,"profile":"shadowEffects","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-observing-their-scopes.js",{"sha256":"65792fc1e9efefcc0097fb11970b1df2d3e7dd59fc8d0c7a6ada30b3536ef773","kind":"lexical","probes":3,"profile":"shadowEffects","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-proxied-observes-boundary.js",{"sha256":"bb7991b8ffac87a1277702818b70014130f5fa02de2ce49f5c0ed2745357ad96","kind":"trap","probes":4,"profile":"shadowEffects","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-functions-can-resolve-callable-returns.js",{"sha256":"e67b7944e96b98758280e2fed69108eef31c68280e699710554ffb8e38578eec","kind":"pair","probes":4,"profile":"shadowEffects","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
]);


function observe(ctx,record,execute,trace) {
  const {kind} = record;
  const T = ctx.TypeError;
  const proto = ctx.Function.prototype;
  const checks = [];
  if (trace && kind === "trap") {
    // Also retain the one assertion executed *inside* assert.throws.
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
      apply(target,self,args) {
        const result = Reflect.apply(target,self,args);
        assert.equal(result,undefined);
        checks.push(args);
        return result;
      },
    });
  }
  const errors = trace && traceThrows(ctx);
  const finish = trace && traceHarness(ctx);
  assert.equal(execute(ctx),undefined);
  if (!trace) return;
  const same = "sameValue";
  const order = {
    fresh:[same],sum:[same],lexical:[same,same],
    pair:[same,same,"notSameValue"],trap:["throws",same,same],
  }[kind];
  const events = finish(record,[same,...order]);
  assert.equal(events[0].args[0],"function");
  const raised = errors(kind === "trap" ? [T] : []);
  if (kind === "trap") {
    assert.equal(Object.getPrototypeOf(raised[0]),T.prototype);
    assert.equal(checks.length,4);
    assert.equal(checks[0][0],"function");
    const [callee,wrapped] = checks[1];
    assert.equal(typeof wrapped,"function");
    assert.equal(callee,wrapped);
    assert.equal(Object.getPrototypeOf(wrapped),proto);
    const [arg,secret] = checks[2];
    assert.equal(arg,secret);
    assert.equal(arg,events[2].args[0]);
    assert.equal(secret.x,2);
    assert.equal(checks[3][0],1);
    return;
  }
  const expected = {fresh:[true],sum:[20],lexical:["red",42],pair:[12,6]}[kind];
  for (const [j,x] of expected.entries()) assert.ok(Object.is(events[j+1].args[0],x));
  if (kind === "pair") {
    const [x,y] = events[3].args;
    assert.notEqual(x,y);
    for (const f of [x,y]) {
      assert.equal(typeof f,"function");
      assert.equal(Object.getPrototypeOf(f),proto);
    }
  }
}
export const shadowEffects = {cases,observe};
