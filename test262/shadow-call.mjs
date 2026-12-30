import assert from "node:assert/strict";
import { traceHarness } from "./shadow-trace.mjs";
import { traceThrows } from "./shadow-throws.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/prototype/evaluate/no-conditional-strict-mode.js",{"sha256":"bf00d2222f5735f59d63e386a74f9271b16f4b4a5aa1b0fd33751db2a76c6955","kind":"sloppy","probes":3,"profile":"shadowCall","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/returns-proxy-callable-object.js",{"sha256":"8b8c9b509b9ac76cd2e9c35de89d6ce8ce4ad9bdc0b25d8106ae01dd22b241b2","kind":"liveProxy","probes":4,"profile":"shadowCall","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-throws-typeerror-on-exceptional-exit.js",{"sha256":"7860f31367276a7c33eb27c58e751333f8a06e21595bc4b2e400091bc8f58a5c","kind":"abrupt","probes":3,"profile":"shadowCall","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-throws-typeerror-on-non-primitive-arguments.js",{"sha256":"487bd53573b4ceb39433ac6901b4fbb81f56c63cf3d66192904a280ef2024ecf","kind":"arguments","probes":7,"profile":"shadowCall","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-throws-typeerror-on-non-primitive-returns.js",{"sha256":"91c3e0496e59f3d93e12a168e5cc9cdf2ffdc308245c8fe4da5e00830da4715a","kind":"returns","probes":6,"profile":"shadowCall","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-functions-accepts-callable-objects.js",{"sha256":"d37a15ee1e6d1190de69b377197691d8b4d6d05a74bbbb93aaab8175a8f06b86","kind":"shapes","probes":8,"profile":"shadowCall","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-functions-new-wrapping-on-each-evaluation.js",{"sha256":"9c34bbff51bc5b47920817de37ced43294c757ed19a5e2a0782f82a2de4af373","kind":"fresh","probes":4,"profile":"shadowCall","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-functions-share-no-properties.js",{"sha256":"6387102345f6438957780d8498dad663474457b1e5a81db4b63497b0e1431682","kind":"secret","probes":3,"profile":"shadowCall","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
]);


function observe(ctx,record,execute,trace) {
  const {kind} = record;
  const T = ctx.TypeError;
  const proto = ctx.Function.prototype;
  const errors = trace && traceThrows(ctx);
  const finish = trace && traceHarness(ctx);
  assert.equal(execute(ctx),undefined);
  if (!trace) return;
  const same = "sameValue";
  const shapes = Array(7).fill("function");
  const fail = Array(5).fill(T);
  const values = {
    sloppy:[42,42],
    liveProxy:["function",42,42],
    abrupt:["ok",T],
    arguments:["function",...fail],
    returns:fail,
    shapes,
    fresh:[null,"function","function"],
    secret:[undefined,"confidential"],
  }[kind];
  const expected = ["function",...values];
  const events = finish(record,expected.map(v=>v === T ? "throws" : v === null ? "notSameValue" : same));
  for (const [i,value] of expected.entries()) {
    const [x,y] = events[i].args;
    if (value === null) {
      assert.notEqual(x,y);
      for (const f of [x,y]) {
        assert.equal(typeof f,"function");
        assert.equal(Object.getPrototypeOf(f),proto);
      }
    } else assert.ok(Object.is(x,value),kind+" assertion "+i);
  }
  const seen = errors(values.filter(v=>v === T));
  assert.equal(new Set(seen).size,seen.length);
  for (const e of seen) assert.equal(Object.getPrototypeOf(e),T.prototype);
}
export const shadowCall = {cases,observe};
