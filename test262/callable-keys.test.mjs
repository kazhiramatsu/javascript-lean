import test from "node:test";
import assert from "node:assert/strict";
import { runInNewContext } from "node:vm";

// Host samples for Test262CallableKeysTests. Only the first two use
// intrinsic string conversion. The foreign rendering samples supply
// the chosen strings directly and receive no corpus coverage credit.
test("computed callable keys preserve literal source and whitespace", () => {
  const [same,spaced] = runInNewContext(`(() => {
    const a = async () => {};
    const b = async () => {};
    const c = async () => { };
    function observe(x, y) {
      const o = { [x]: "a", [y]: "b" };
      return [String(x), String(y), Object.keys(o).length, o[x], o[y]];
    }
    return [observe(a,b),observe(a,c)];
  })()`,{}, {timeout:1000});
  assert.deepEqual(Array.from(same),["async () => {}","async () => {}",1,"b","b"]);
  assert.deepEqual(Array.from(spaced),["async () => {}","async () => { }",2,"a","b"]);
});

test("stable fallback strings can collide or stay distinct", () => {
  const first = "function a() { [native code] }", second = "function b() { [native code] }";
  const shared = "function () { [native code] }";
  for (const [x,y,n,a] of [[first,second,2,"a"],[shared,shared,1,"b"]]) {
    const o = { [x]: "a", [y]: "b" };
    assert.deepEqual([Object.keys(o).length,o[x],o[y]],[n,a,"b"]);
  }
});
