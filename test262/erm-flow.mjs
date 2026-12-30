import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

export const ermFlowSite = path => cases.has(path);

const cases = new Map([
  ["test/staging/explicit-resource-management/await-using-in-async-function-call-with-await.js",{"sha256":"231717d3dd0c975d2b49c8d4b976abdf6dfedf9d30712ea6ec6aef9793a337e4","kind":"awaited","probes":0,"profile":"asyncErmFlow"}],
  ["test/staging/explicit-resource-management/await-using-in-async-function-call-without-await.js",{"sha256":"93d97458b15049041cfb945e042b118efa6c6afceb2feaa6dbadb3bd4e7255c1","kind":"detached","probes":0,"profile":"asyncErmFlow"}],
  ["test/staging/explicit-resource-management/await-using-in-block.js",{"sha256":"904faa6ed92c64f72add7c14859f830c9189b97f12592763730513eb9c838a38","kind":"block","probes":0,"profile":"asyncErmFlow"}],
  ["test/staging/explicit-resource-management/await-using-with-sync-dispose-method.js",{"sha256":"3e88d139adbed96a7f2575ef0e3ab36070f7cf2cb5aee73078303a816978180b","kind":"fallback","probes":0,"profile":"asyncErmFlow"}],
  ["test/staging/explicit-resource-management/mixed-call-dispose-methods.js",{"sha256":"eed8d214cb32fb6c408394f9ad65c9d30a772e731167e053776eb235a533f272","kind":"mixed","probes":0,"profile":"asyncErmFlow"}],
]);
export function ermFlowMetadata(row,profile,source) {
  if (profile !== "asyncErmFlow") return null;
  const {path} = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.flags,["async"],path);
  assert.deepEqual(row.includes,["asyncHelpers.js","compareArray.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js","compareArray.js"],path);
  return spec;
}


const install = new Script(`(() => {
  const { apply } = Reflect, push = Array.prototype.push;
  const state = { events: [], pushes: [], compared: [], resumed: false };
  const note = (k) => apply(push, state.events, [k]);
  function wrap(obj, k, trap) { obj[k] = new Proxy(obj[k], { apply: trap }); }
  wrap(Array.prototype, "push", (f,x,args) => {
    const len = apply(f,x,args);
    if (state.pushes.length === 0)
      Promise.resolve().then(() => { state.resumed = true; });
    apply(push,state.pushes,[{ x, args, len, resumed: state.resumed }]);
    note("push" + args[0]);
    return len;
  });
  wrap(assert, "compareArray", (f,x,args) => {
    note("compare");
    apply(push,state.compared,[{ args, at: [...args[0]], resumed: state.resumed }]);
    return apply(f,x,args);
  });
  wrap(globalThis, "$DONE", (f,x,args) => {
    note("done");
    return apply(f,x,args);
  });
  return state;
})()`, { filename: "inspect-erm-flow.js" });

export function monitorErmFlow(ctx, path) {
  const {kind} = cases.get(path);
  const s = install.runInContext(ctx, { timeout: 1000 });
  return result => {
    assert.equal(result, undefined, path);
    const early = kind === "detached";
    const expected = (early || kind === "awaited") ? [43,42] : [44,43,42];
    const observed = early ? [43] : expected;
    assert.deepEqual([...s.events], early ? ["push43","compare","push42","done"] :
      [...expected.map(n => "push" + n), "compare","done"], path);
    assert.equal(s.compared.length, 1, path);
    assert.equal(s.pushes.length, expected.length, path);
    const {args,at,resumed} = s.compared[0];
    assert.equal(args.length, 2, path);
    assert.notEqual(args[0], args[1], path);
    assert.deepEqual([...at], observed, path);
    assert.deepEqual([...args[1]], observed, path);
    assert.deepEqual([...args[0]], expected, path);
    assert.equal(resumed, !early, path);
    for (const [i,n] of expected.entries()) {
      const p = s.pushes[i];
      assert.equal(p.x, args[0], path);
      assert.deepEqual([...p.args], [n], path);
      assert.equal(p.len, i + 1, path);
      assert.equal(p.resumed, n === 42 && kind !== "mixed", path);
    }
  };
}
