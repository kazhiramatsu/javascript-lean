import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/completion-values.js",{"sha256":"9ca9d0d7af85e5a300682c22ab258cf6339df9a2b0e537ea336dccdd1a64ae2a","kind":"completion"}],
]);


export function permitsEval(row) {
  const spec=cases.get(row.path);
  return Boolean(spec && row.sha256===spec.sha256 && row.modes.length===2 &&
    row.modes[0]==="sloppy" && row.modes[1]==="strict");
}

export const observer=makeObserver(cases,(ctx,row)=>{
  const {path}=row;
  assert.ok(permitsEval(row),path);
  const pristine=ctx.eval;
  assert.equal(typeof pristine,"function",path);
  // Leave intrinsic eval untouched to preserve a direct eval call.
  const expected=[42,42,undefined,undefined,42,42,undefined,undefined,42,42,42,42];
  const checked=sameChecks(ctx,path,expected.map(x=>[x,x]));
  const passed=noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,pristine,path);
    checked();
    passed();
    bindings(ctx,path,["x","e"],new Map());
  };
});
