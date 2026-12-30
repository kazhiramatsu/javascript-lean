import assert from "node:assert/strict";
import { Script } from "node:vm";
import { traceHarness } from "./shadow-trace.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/prototype/evaluate/returns-symbol-values.js",{"sha256":"43e76f326a2119fdb9af40dd2c50d8dcd7d35ea3e65be11db3adf02ebafeee1e","kind":"registry","probes":9,"profile":"shadowSymbol","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
]);


function observe(ctx,record,execute,trace) {
  const S = ctx.Symbol;
  const keyFor = S.keyFor;
  const finish = trace && traceHarness(ctx);
  assert.equal(execute(ctx),undefined);
  if (!trace) return;
  const events = finish(record,Array(9).fill("sameValue"));
  const local = new Script("s").runInContext(ctx,{timeout:1000});
  const [foreign,again] = events[5].args;
  assert.equal(typeof local,"symbol");
  assert.equal(typeof foreign,"symbol");
  assert.notEqual(local,foreign);
  assert.equal(foreign,again);
  assert.equal(keyFor(local),undefined);
  assert.equal(keyFor(foreign),"my symbol name");
  const expected = ["function","symbol",S,S.prototype,"Symbol(foobar)",foreign,
    "my symbol name",undefined,"foobar"];
  for (const [i,x] of expected.entries()) assert.equal(events[i].args[0],x);
}
export const shadowSymbol = {cases,observe};
