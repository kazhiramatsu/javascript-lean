import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/S12.14_A15.js",{"sha256":"7d585da538d4f9a8cb5ad60f234c4b96c6ddeea672538d99a713d1596ee99a3d","kind":"switches"}],
  ["test/language/statements/try/S12.14_A5.js",{"sha256":"58815c3c94ded9408b1017e3dd048d00561deba52d2e8a2dd0c7fe485c572238","kind":"sentinels"}],
]);


const slots = ["SwitchTest1","SwitchTest2","SwitchTest3","c2","x3","e","value","result"];
const events = [
  ["set","c2",0],["get","c2",0],
  ["set","c2",1],["get","c2",1],
  ["set","x3",2],["get","x3",2]
];

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row;
  const clean = noFailure(ctx,path);
  const full = spec.kind === "switches";
  return result => {
    assert.equal(result,undefined,path);
    clean();
    const expected = new Map();
    for (const name of slots.slice(0,full ? 3 : 1)) {
      const f = ctx[name];
      assert.equal(typeof f,"function",path);
      assert.equal(f.name,name,path);
      assert.equal(f.length,1,path);
      expected.set(name,f);
    }
    if (full) {
      expected.set("c2",1);
      expected.set("x3",2);
    }
    bindings(ctx,path,slots,expected);
    if (full) instrument(row,mode,spec,source,other => {
      const complete = counters(other,path,["c2","x3"],events);
      return value => {
        assert.equal(value,undefined,path);
        complete();
      };
    });
    // This separate realm repeats only the calls already exercised in the
    // original source. No new call is made in the primary context.
    instrument(row,mode,spec,source,other => {
      return value => {
        assert.equal(value,undefined,path);
        assert.equal(other.SwitchTest1(1),4,path);
        assert.equal(other.SwitchTest1(4),64,path);
        if (full) {
          other.c2 = 0;
          assert.equal(other.SwitchTest2(1),4,path);
          assert.equal(other.c2,0,path);
          assert.equal(other.SwitchTest2(0),2,path);
          assert.equal(other.c2,1,path);
          assert.equal(other.SwitchTest3(0),2,path);
        }
      };
    });
  };
});
