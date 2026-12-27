import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const edition = "ECMAScript 2027 draft of 2026-12-23";
const path = "test/language/statements/using/cptn-value.js";
const digest = "0df6b3b20fd2978de7ee4b395c76766f562c5818e477efee313ac91558b33596";

export const usingDraftFor = key => key === path ? "completionUsingDraft" : undefined;

export function usingDraftPlan(row, source) {
  const plan = usingDraftMetadata(row);
  assert.equal(createHash("sha256").update(source).digest("hex"),digest,path);
  return plan;
}

export function usingDraftMetadata(row) {
  assert.equal(row.path,path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual(row.features,["explicit-resource-management"],path);
  assert.deepEqual([row.phase,row.type,row.flags,row.includes,row.modes,row.harness],
    ["positive",null,[],[],["sloppy","strict"],["assert.js","sta.js"]],path);
  return { strings:true,edition };
}

const names = [1,2,3,5,7,8].map(i => "test262id"+i);
const inspect = new Script(names.map(name => "typeof "+name+" === 'undefined'").join(" && "),
  { filename:"using-block-inspection.js" });

export function monitorUsingDraft(ctx,row,mode,plan) {
  assert.equal(row.path,path);
  assert.equal(plan.edition,edition,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const expected = [
    [undefined,undefined,"Single declaration"],
    [undefined,undefined,"Multiple declarations"],
    [4,4],
    [6,6]
  ];
  let calls = 0;
  function privateBindings() {
    for (const name of names) assert.equal(name in ctx,false,path);
    assert.equal(inspect.runInContext(ctx,{ timeout:1000 }),true,path);
  }
  privateBindings();
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      assert.deepEqual(Array.from(args),expected[calls],path);
      privateBindings();
      calls++;
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(calls,expected.length,path);
    privateBindings();
  };
}
