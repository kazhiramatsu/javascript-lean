import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

export const ermYieldSite = path => cases.has(path);

const cases = new Map([
  ["test/staging/explicit-resource-management/await-using-in-async-generator-body.js",{"sha256":"4c314f72089a3629b52f92279fa9235f9049ce49bb93853f1248b72fb92fedeb","kind":"generator","probes":2,"profile":"asyncErmYield"}],
]);
export function ermYieldMetadata(row,profile,source) {
  if (profile !== "asyncErmYield") return null;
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
  const { apply, getPrototypeOf } = Reflect;
  const push = Array.prototype.push, then = Promise.prototype.then;
  const iteratorProto = getPrototypeOf(getPrototypeOf((async function* () {})()));
  const s = { events: [], calls: [], compared: [], same: [], writes: [],
    ordinary: Object.prototype, method: Symbol.asyncDispose };
  const note = k => apply(push,s.events,[k]);
  function wrap(o,k,trap) { o[k] = new Proxy(o[k],{ apply: trap }); }
  wrap(iteratorProto, "next", (f,x,args) => {
    const i = s.calls.length + 1;
    note("next" + i);
    const r = apply(f,x,args);
    note("return" + i);
    const entry = { x, args, r };
    apply(push,s.calls,[entry]);
    apply(then,r,[
      result => { entry.result = result; note("resolve" + i); },
      () => note("reject" + i)
    ]);
    return r;
  });
  wrap(Array.prototype, "push", (f,x,args) => {
    const len = apply(f,x,args);
    apply(push,s.writes,[{ x, args, len }]);
    note("push" + args[0]);
    return len;
  });
  wrap(assert, "compareArray", (f,x,args) => {
    note("compare");
    apply(push,s.compared,[{ args, at: [...args[0]] }]);
    return apply(f,x,args);
  });
  wrap(assert, "sameValue", (f,x,args) => {
    note("same");
    apply(push,s.same,[args]);
    return apply(f,x,args);
  });
  wrap(globalThis, "$DONE", (f,x,args) => {
    note("done");
    return apply(f,x,args);
  });
  return s;
})()`, { filename: "inspect-erm-yield.js" });

export function monitorErmYield(ctx, path) {
  assert.ok(cases.has(path), path);
  const s = install.runInContext(ctx, { timeout: 1000 });
  return result => {
    assert.equal(result, undefined, path);
    assert.deepEqual([...s.events], ["next1","return1","resolve1","compare","next2",
      "push42","return2","push43","resolve2","same","same","compare","done"], path);
    for (const a of [s.calls,s.compared,s.same,s.writes]) assert.equal(a.length, 2, path);
    const [one,two] = s.calls;
    assert.equal(one.x, two.x, path);
    assert.notEqual(one.r, two.r, path);
    assert.notEqual(one.result, two.result, path);
    const log = s.compared[0].args[0];
    for (const [i,entry] of [one,two].entries()) {
      assert.equal(entry.args.length, 0, path);
      assert.equal(types.isPromise(entry.r), true, path);
      assert.equal(Object.getPrototypeOf(entry.result), s.ordinary, path);
      assert.deepEqual(Reflect.ownKeys(entry.result), ["value","done"], path);
      assert.equal(entry.result.done, i === 1, path);
      const w = s.writes[i];
      assert.equal(w.x, log, path);
      assert.equal(w.len, i + 1, path);
      assert.deepEqual([...w.args], [42+i], path);
      const c = s.compared[i], expected = i === 0 ? [] : [42,43];
      assert.equal(c.args.length, 2, path);
      assert.equal(c.args[0], log, path);
      assert.notEqual(c.args[1], log, path);
      assert.deepEqual([...c.args[1]], expected, path);
      assert.deepEqual([...c.at], expected, path);
    }
    const x = one.result.value;
    assert.equal(Object.getPrototypeOf(x), s.ordinary, path);
    assert.deepEqual(Reflect.ownKeys(x), ["value", s.method], path);
    assert.equal(x.value, 1, path);
    assert.equal(typeof x[s.method], "function", path);
    assert.equal(two.result.value, undefined, path);
    assert.deepEqual([...s.same[0]], [undefined,undefined], path);
    assert.deepEqual([...s.same[1]], [true,true], path);
    assert.deepEqual([...log], [42,43], path);
  };
}
