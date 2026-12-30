import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

export const ermLoopSite = path => cases.has(path);

const cases = new Map([
  ["test/staging/explicit-resource-management/await-using-in-for-in-statement.js",{"sha256":"b504b5d96acfcd443a27f49b81afb2d39153b97d56fe7dcd34d69add88e03b31","kind":"keys","probes":0,"profile":"asyncErmLoop"}],
  ["test/staging/explicit-resource-management/await-using-in-for-of-statement.js",{"sha256":"2c51a9d94f5de18bb69875f729c44d53f6f8b75eb40dfe4b7643de5adcb7a3a5","kind":"values","probes":0,"profile":"asyncErmLoop"}],
  ["test/staging/explicit-resource-management/await-using-in-for-statement.js",{"sha256":"a52f82ed40c6c96c38cd05d9962d5006bba511caa735ecd8411e5a34bc5096c6","kind":"counter","probes":0,"profile":"asyncErmLoop"}],
]);
export function ermLoopMetadata(row,profile,source) {
  if (profile !== "asyncErmLoop") return null;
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
  const state = { events: [], pushes: [], compared: [], resumed: 0 };
  const note = (k) => apply(push, state.events, [k]);
  function wrap(obj, k, trap) { obj[k] = new Proxy(obj[k], { apply: trap }); }
  wrap(Array.prototype, "push", (f,x,args) => {
    const len = apply(f,x,args);
    Promise.resolve().then(() => { state.resumed++; });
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
})()`, { filename: "inspect-erm-loop.js" });

export function monitorErmLoop(ctx, path) {
  const {kind} = cases.get(path);
  const s = install.runInContext(ctx, { timeout: 1000 });
  return result => {
    assert.equal(result, undefined, path);
    const expected = kind === "keys" ? ["0","1","2"] :
      kind === "counter" ? [0,1,2,3] : [0,1,2];
    assert.deepEqual([...s.events], [...expected.map(n => "push" + n), "compare","done"], path);
    assert.equal(s.compared.length, 1, path);
    assert.equal(s.pushes.length, expected.length, path);
    const {args,at,resumed} = s.compared[0];
    assert.equal(args.length, 2, path);
    assert.notEqual(args[0], args[1], path);
    assert.deepEqual([...at], expected, path);
    assert.deepEqual([...args[1]], expected, path);
    assert.deepEqual([...args[0]], expected, path);
    assert.equal(resumed, expected.length - 1, path);
    assert.equal(s.resumed, expected.length, path);
    for (const [i,n] of expected.entries()) {
      const p = s.pushes[i];
      assert.equal(p.x, args[0], path);
      assert.deepEqual([...p.args], [n], path);
      assert.equal(p.len, i + 1, path);
      assert.equal(p.resumed, i, path);
    }
  };
}
