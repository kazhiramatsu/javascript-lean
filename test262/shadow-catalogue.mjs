import assert from "node:assert/strict";
import { traceHarness } from "./shadow-trace.mjs";
import { traceThrows } from "./shadow-throws.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-from-return-values-share-no-identity.js",{"sha256":"c5aad79fc6912f0dac5728b9fa5c2cfeb8a964a4ce1fe3a3abdc8302a0a9b3b8","kind":"factory","probes":23,"profile":"shadowCatalogue","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-functions-share-no-properties-extended.js",{"sha256":"7c24188d26c402fe7a65b79fd8a10d5959d912562501d4a94665d30bf4874da8","kind":"evaluate","probes":18,"profile":"shadowCatalogue","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
]);


function observe(ctx,record,execute,trace) {
  const T = ctx.TypeError;
  const errors = trace && traceThrows(ctx);
  const finish = trace && traceHarness(ctx);
  assert.equal(execute(ctx),undefined);
  if (!trace) return;
  const values = ["function"];
  for (const answers of [[42],[14],[undefined,39,1],[T],[T]]) {
    values.push("function",...answers,undefined);
    if (record.kind === "factory") values.push(false);
  }
  const events = finish(record,values.map(x=>x === T ? "throws" : "sameValue"));
  for (const [i,x] of values.entries()) assert.ok(Object.is(events[i].args[0],x),"call "+i);
  const seen = errors([T,T]);
  assert.notEqual(seen[0],seen[1]);
  for (const error of seen) assert.equal(Object.getPrototypeOf(error),T.prototype);
}
export const shadowCatalogue = {cases,observe};
