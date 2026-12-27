import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/await-using/syntax/await-using-allows-multiple-bindings.js",{"sha256":"ad65366fef06b789bce22ecc9f5203bc0e8bca380275e81a15a04e89b885e33e","kind":"asyncDeclarations","probes":0}],
  ["test/language/statements/await-using/syntax/await-using-valid-for-await-using-of-of.js",{"sha256":"bb7d4c69dc2efecce9ee984a9bf57f8bd5d4c2995cead1ea4eda4de7a77ea1d6","kind":"asyncFor","probes":0}],
  ["test/language/statements/using/syntax/using-allows-bindingidentifier.js",{"sha256":"de76077ca6f82d4eeb434dc5c9e304a8972bbb63c28b00f9891971b6c8de54d8","kind":"null","probes":0}],
  ["test/language/statements/using/syntax/using-allows-multiple-bindings.js",{"sha256":"3b463cdfc4c4419ef8e3c60358d048e864c2ebec6edb6859e8362003d6bb8066","kind":"pair","probes":0}],
  ["test/language/statements/using/syntax/using-for-statement.js",{"sha256":"9b3a23111d2192f93cd99a473fbba7c154ba3e52dd11b66ac1ee1453268f7329","kind":"breaks","probes":0}],
  ["test/language/statements/using/syntax/using-for-using-of-of.js",{"sha256":"84359a4714556863cf46d911cace0fcc6525b993fc0b25265411bfe5aad85b2c","kind":"assignment","probes":2}],
]);

export const usingLookaheadFor = path => cases.has(path) ? "usingLookaheadDraft" : undefined;

export function usingLookaheadDraftMetadata(row) {
  const { path } = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.ok(row.features.includes("explicit-resource-management"),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.includes,row.modes,row.harness],
    ["positive",null,[],[],["sloppy","strict"],["assert.js","sta.js"]],path);
  return spec;
}

export function usingLookaheadDraftPlan(row,source) {
  const spec = usingLookaheadDraftMetadata(row);
  assert.equal(createHash("sha256").update(source).digest("hex"),spec.sha256,row.path);
  return spec;
}

function inspect(ctx,src) {
  return new Script(src,{ filename:"using-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

export function monitorUsingLookaheadDraft(ctx,row,mode,spec) {
  const {path} = row;
  assert.equal(spec,cases.get(path),path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  const probes = [];
  const original = ctx.assert.sameValue;
  ctx.assert.sameValue = new Proxy(original,{
    apply(fn,receiver,args) {
      assert.equal(args.length,2,path);
      const expected = probes.length === 0 ? 1 : 7;
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      const value = Reflect.apply(fn,receiver,args);
      assert.equal(value,undefined,path);
      probes.push(expected);
      return value;
    }
  });
  return value => {
    const keepsDirective = spec.kind !== "assignment" && spec.kind !== "breaks";
    assert.equal(value,keepsDirective && mode === "strict" ? "use strict" : undefined,path);
    assert.equal(probes.length,spec.probes,path);
    if (spec.kind.startsWith("async")) {
      assert.equal(typeof ctx.f,"function",path);
      assert.equal(ctx.f.name,"f",path);
      assert.equal(ctx.f.length,0,path);
      assert.equal(Object.getPrototypeOf(ctx.f),inspect(ctx,"Object.getPrototypeOf(async function(){})"),path);
    } else {
      assert.equal(Object.hasOwn(ctx,"f"),false,path);
    }
    for (const name of ["x","y"]) assert.equal(Object.hasOwn(ctx,name),false,path);
    if (spec.kind === "assignment") {
      assert.equal(ctx.using,7,path);
      assert.ok(Array.isArray(ctx.result),path);
      assert.equal(ctx.result.length,1,path);
      assert.equal(ctx.result[0],7,path);
      assert.ok(Array.isArray(ctx.of),path);
      assert.equal(ctx.of.length,3,path);
      for (let i = 0; i < 3; i++) {
        assert.ok(Array.isArray(ctx.of[i]),path);
        assert.equal(ctx.of[i].length,1,path);
        assert.equal(ctx.of[i][0],9-i,path);
      }
    } else {
      for (const name of ["using","of","result"]) assert.equal(Object.hasOwn(ctx,name),false,path);
    }
  };
}
