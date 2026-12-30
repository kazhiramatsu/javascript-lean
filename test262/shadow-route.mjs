import assert from "node:assert/strict";
import { traceHarness } from "./shadow-trace.mjs";

const cases = new Map([
  ["test/built-ins/ShadowRealm/prototype/evaluate/nested-realms.js",{"sha256":"cfade2c9a77ea1a3796badfabcd14f16041906bd695a80118e9ac774af9887d5","kind":"fields","probes":7,"profile":"shadowRoute","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-multiple-different-realms-nested.js",{"sha256":"6ec711e5d8f1febecf6df0a0ae9ec6d064f2fadc42ff7fc5dd1b7c0a4a79fd47","kind":"nested","probes":11,"profile":"shadowRoute","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
  ["test/built-ins/ShadowRealm/prototype/evaluate/wrapped-function-multiple-different-realms.js",{"sha256":"dfe974ac479da0f7bddc29461266243a6d0717ec484aec2ddb21c5b99c5864ec","kind":"separate","probes":11,"profile":"shadowRoute","features":["ShadowRealm"],"harness":["assert.js","sta.js"]}],
]);


function observe(ctx,record,execute,trace) {
  const {kind} = record;
  const fnProto = ctx.Function.prototype;
  const realmProto = ctx.ShadowRealm.prototype;
  const finish = trace && traceHarness(ctx);
  assert.equal(execute(ctx),undefined);
  if (kind === "fields") assert.equal(ctx.myValue,"a");
  else assert.equal(ctx.count,0);
  if (!trace) return;
  const same = "sameValue";
  const diff = "notSameValue";
  if (kind === "fields") {
    const all = finish(record,Array(7).fill(same));
    assert.deepEqual(all.map(x=>x.args[0]),["function","a","b","c","a","d","c"]);
    return;
  }
  const nested = kind === "nested";
  const [init,e1,e2,e3,...counts] = finish(record,[nested ? same : diff,diff,diff,diff,...Array(7).fill(same)]);
  if (nested) assert.equal(init.args[0],"function");
  else {
    assert.notEqual(init.args[0],init.args[1]);
    assert.equal(Object.getPrototypeOf(init.args[0]),realmProto);
    assert.equal(Object.getPrototypeOf(init.args[1]),realmProto);
  }
  const [returned,one] = e1.args;
  const [loaded,again] = e2.args;
  assert.equal(one,again);
  assert.equal(e3.args[0],loaded);
  assert.equal(e3.args[1],returned);
  assert.equal(new Set([one,returned,loaded]).size,3);
  for (const f of [one,returned,loaded]) {
    assert.equal(typeof f,"function");
    assert.equal(Object.getPrototypeOf(f),fnProto);
  }
  assert.deepEqual(counts.map(x=>x.args[0]),[0,1,1,2,2,0,0]);
}
export const shadowRoute = {cases,observe};
