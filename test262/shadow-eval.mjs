import assert from "node:assert/strict";
import { traceHarness } from "./shadow-trace.mjs";
import { traceThrows } from "./shadow-throws.mjs";
import { otherGlobal } from "./shadow-foreign.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/prototype/evaluate/errors-from-the-other-realm-is-wrapped-into-a-typeerror.js",{"sha256":"ea2eef14d72eed7840cde44d4362c714ba656b837d345ca30437fdf131246131","kind":"abrupt","probes":7,"profile":"shadowEval","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/returns-primitive-values.js",{"sha256":"4f93d5971492d68e2adb99444de2afa12ec6d573a85da27d2db7d590a2e07df2","kind":"primitive","probes":12,"profile":"shadowEval","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/throws-error-from-ctor-realm.js",{"sha256":"182395e51c580cb74c9ae3970eda2d9e8ed981f862c126894ec3f5294a68fd7e","kind":"other","probes":6,"profile":"shadowEvalOther","features":["ShadowRealm","cross-realm","Reflect"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/throws-syntaxerror-on-bad-syntax.js",{"sha256":"11c1fa7892eaad14f57dbae7030626038764486bc786bbe65f0f6b34f673be02","kind":"early","probes":4,"profile":"shadowEval","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/throws-typeerror-if-evaluation-resolves-to-non-primitive.js",{"sha256":"152d618f0ba7f37745a7001908cc32d017f4372b857c09725a61b3fc96e29baf","kind":"noncallable","probes":5,"profile":"shadowEval","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
]);

function observe(ctx,record,execute,trace) {
  const {kind} = record;
  const foreign = kind === "other" ? otherGlobal(ctx) : undefined;
  const owner = foreign?.global ?? ctx;
  const {TypeError:T,SyntaxError:S} = owner;
  const proto = owner.ShadowRealm.prototype;
  const expected = {
    other:[T,T,T,S,T],
    early:[S,S,S],
    abrupt:[S,T,T,T,T,T],
    noncallable:[T,T,T,T],
    primitive:[],
  }[kind];
  const errors = trace && traceThrows(ctx);
  const finish = trace && traceHarness(ctx);
  assert.equal(execute(ctx),undefined);
  foreign?.done();
  if (foreign) {
    assert.equal(ctx.OtherTypeError,T);
    assert.equal(ctx.OtherSyntaxError,S);
    assert.equal(ctx.OtherShadowRealm,owner.ShadowRealm);
    assert.equal(Object.getPrototypeOf(ctx.realm),proto);
  }
  if (!trace) return;
  const order = kind === "primitive" ? [...Array(11).fill("sameValue"),"assert"]
    : ["sameValue",...expected.map(()=>"throws")];
  const events = finish(record,order);
  const seen = errors(expected);
  assert.equal(new Set(seen).size,seen.length);
  for (const [index,error] of seen.entries())
    assert.equal(Object.getPrototypeOf(error),expected[index].prototype);
  if (kind === "primitive") {
    const outcomes = ["function",2,null,undefined,undefined,true,false,undefined,undefined,-0,"str",true];
    for (const [index,x] of outcomes.entries()) assert.ok(Object.is(events[index].args[0],x));
  }
}
export const shadowEval = {cases,observe};
