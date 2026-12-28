import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, instrument, makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/block/scope-lex-close.js",{"sha256":"84cdf4b76803545630946257e62f4c12f5fbc021511a166f58deffee7ffc8b3d","kind":"late","probes":2}],
  ["test/language/statements/block/scope-lex-open.js",{"sha256":"f6480da4491cdb79024ee9e2123c435eb6b9c3d2cca37902c47fb57649c6ab77","kind":"lexical","probes":2}],
  ["test/language/statements/block/scope-var-none.js",{"sha256":"9685ac47f8b17c7562cf01e8470da3bdb11ca0021d1864fb5eb2d908e62ce95c","kind":"shared","probes":3}],
]);

function read(ctx,code) {
  return new Script(code).runInContext(ctx,{timeout:1000});
}

function expected(kind) {
  if (kind === "shared") {
    return ["reference preceding statement","reference within statement","reference following statement"]
      .map(name => ["inside","inside",name]);
  }
  return [["outside","outside"],["inside","inside"]];
}

function callable(f,name,path) {
  assert.equal(typeof f,"function",path);
  for (const [k,v] of [["name",name],["length",0]]) {
    const d = Object.getOwnPropertyDescriptor(f,k);
    assert.ok(d,path);
    assert.equal(d.value,v,path);
    assert.equal(d.writable,false,path);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,true,path);
  }
  return f;
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const {kind} = spec;
  const checks = expected(kind);
  assert.equal(checks.length,spec.probes,path);
  const verify = sameChecks(ctx,path,checks);
  const late = kind === "late";
  const shared = kind === "shared";
  const name = late ? "probe" : "probeInside";
  return value => {
    assert.equal(value,undefined,path);
    verify();
    const inner = callable(ctx[name],name,path);
    const globals = new Map([[name,inner]]);
    if (!late) {
      const before = callable(ctx.probeBefore,"probeBefore",path);
      assert.notEqual(inner,before,path);
      globals.set("probeBefore",before);
    }
    if (shared) globals.set("x","inside");
    bindings(ctx,path,["x","probe","probeBefore","probeInside"],globals);
    assert.equal(read(ctx,"x"),shared ? "inside" : "outside",path);
    // Separate post-state experiment. No mutation in the primary context.
    instrument(row,mode,spec,source,other => final => {
      assert.equal(final,undefined,path);
      assert.equal(read(other,"x='edited'"),"edited",path);
      if (!late) assert.equal(read(other,"probeBefore()"),"edited",path);
      assert.equal(read(other,name+"()"),shared ? "edited" : "inside",path);
    });
  };
});
