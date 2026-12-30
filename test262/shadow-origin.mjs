import assert from "node:assert/strict";
import { scriptContext } from "./realm.mjs";
import { traceHarness } from "./shadow-trace.mjs";
import { traceThrows } from "./shadow-throws.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-proto-from-caller-realm.js",{"sha256":"277a35f8e96f37a1a95fc958a13d9ded1d54c6dfedd047ec75af450dfa79215a","kind":"prototype","probes":6,"profile":"shadowOrigin","features":["ShadowRealm","cross-realm","Reflect"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-throws-typeerror-from-caller-realm.js",{"sha256":"c3cef91088fe97016b44f69f9b2c4d4cc72e536729dbd931035d4779cdc0f3c2","kind":"exceptions","probes":5,"profile":"shadowOrigin","features":["ShadowRealm","cross-realm","Reflect"],"harness":["assert.js","sta.js"]}],
]);


function observe(ctx,record,execute,trace) {
  const guests = [0,1].map(()=>scriptContext({codeGeneration:{strings:false,wasm:false}}));
  const [a,b] = guests;
  for (const name of ["ShadowRealm","Function","TypeError"]) {
    assert.equal(typeof a[name],"function");
    assert.equal(typeof b[name],"function");
    assert.equal(new Set([ctx[name],a[name],b[name]]).size,3);
  }
  let calls = 0;
  Object.defineProperty(ctx,"$262",{value:Object.freeze({
    createRealm(...args) {
      assert.equal(args.length,0);
      assert.ok(calls < 2);
      return Object.freeze({global:guests[calls++]});
    },
  })});
  const errors = trace && traceThrows(ctx);
  const finish = trace && traceHarness(ctx);
  assert.equal(execute(ctx),undefined);
  assert.equal(calls,2);
  assert.equal(ctx.other,a);
  assert.equal(ctx.yetAnother,b);
  assert.equal(ctx.OtherShadowRealm,a.ShadowRealm);
  assert.equal(ctx.YetAnotherShadowRealm,b.ShadowRealm);
  assert.equal(Object.getPrototypeOf(ctx.realm),a.ShadowRealm.prototype);
  if (!trace) return;
  if (record.kind === "prototype") {
    const events = finish(record,Array(6).fill("sameValue"));
    errors([]);
    const [p,q] = [a.Function.prototype,b.Function.prototype];
    assert.equal(ctx.OtherFunctionPrototype,p);
    assert.equal(ctx.YetAnotherFunctionPrototype,q);
    assert.equal(Object.getPrototypeOf(ctx.checkArgWrapperFn),p);
    assert.equal(Object.getPrototypeOf(ctx.fn),q);
    for (const [i,value] of ["function",true,p,p,q,q].entries()) assert.equal(events[i].args[0],value);
  } else {
    const events = finish(record,["sameValue",...Array(4).fill("throws")]);
    assert.equal(events[0].args[0],"function");
    assert.equal(ctx.OtherTypeError,a.TypeError);
    assert.equal(ctx.YetAnotherTypeError,b.TypeError);
    const expected = [a.TypeError,a.TypeError,b.TypeError,b.TypeError];
    const seen = errors(expected);
    assert.equal(new Set(seen).size,4);
    for (const [i,err] of seen.entries()) assert.equal(Object.getPrototypeOf(err),expected[i].prototype);
  }
}
export const shadowOrigin = {cases,observe};
