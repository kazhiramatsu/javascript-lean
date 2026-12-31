import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const path = "test/staging/sm/Function/redefine-arguments-length.js";
const cases = new Map([[path,Object.freeze({
  profile:"argumentLengthView",
  sha256:"4e3905913a6a170b49f0e889974e7cae13ba21a38d54bfa3f642afcb3c35225d"
})]]);

export const argumentLengthView = makeObserver(cases,(ctx,row) => {
  assert.deepEqual(row.flags,[],path);
  assert.deepEqual(row.features,[],path);
  assert.deepEqual(row.includes,[],path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  // The separator never appears in the singleton result. The only
  // host-dependent premise is the untouched Intl rendering of one.
  const display = ctx.Number.prototype.toLocaleString;
  assert.equal(Reflect.apply(display,1,[undefined,undefined]),"1",path);
  const expected = [17,17,17,17,"foo",...Array(16).fill(undefined),"1","1"];
  const finish = sameChecks(ctx,path,expected.map(v => [v,v]));
  return result => {
    finish(result);
    assert.equal(result,undefined,path);
    assert.equal(ctx.Number.prototype.toLocaleString,display,path);
  };
});
