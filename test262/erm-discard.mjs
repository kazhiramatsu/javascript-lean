import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

export const ermDiscardSite = path => cases.has(path);

const cases = new Map([
  ["test/staging/explicit-resource-management/async-disposal-from-sync-method-returning-a-promise.js",{"sha256":"32a4155bd7869194c4827c3b9088fbf18fe6ab5c91399089ed47dde5c2820f86","kind":"pending","probes":0,"profile":"asyncErmDiscard"}],
]);
export function ermDiscardMetadata(row,profile,source) {
  if (profile !== "asyncErmDiscard") return null;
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
  const {apply,ownKeys} = Reflect, push = Array.prototype.push, then = Promise.prototype.then;
  const s = {events: [], writes: [], pendingSettled: false, marker: false};
  const note = k => apply(push,s.events,[k]);
  function wrap(o,k,trap) { o[k] = new Proxy(o[k],{ apply: trap }); }
  wrap(Promise,"withResolvers",(f,x,args) => {
    note("allocate");
    const c = apply(f,x,args);
    s.methodOK = x === Promise && args.length === 0;
    s.capability = c;
    s.held = c.promise;
    return c;
  });
  wrap(AsyncDisposableStack.prototype,"use",(f,x,args) => {
    note("use");
    s.resource = args[0];
    s.stack = x;
    s.useOK = args.length === 1 && ownKeys(s.resource).length === 1 &&
      s.resource[Symbol.asyncDispose] === undefined;
    wrap(s.resource,Symbol.dispose,(fn,receiver,a) => {
      note("sync");
      s.invocationOK = receiver === s.resource && a.length === 0;
      s.sync = apply(fn,receiver,a);
      return s.sync;
    });
    s.used = apply(f,x,args);
    return s.used;
  });
  wrap(AsyncDisposableStack.prototype,"disposeAsync",(f,x,args) => {
    note("dispose");
    s.closeOK = x === s.stack && args.length === 0;
    s.close = apply(f,x,args);
    note("returned");
    apply(then,s.close,[v => { note("fulfilled"); s.undefined = v === undefined; },
      () => note("rejected")]);
    return s.close;
  });
  wrap(Array.prototype,"push",(f,x,args) => {
    const len = apply(f,x,args);
    apply(push,s.writes,[{x,args,len}]);
    note("push"+args[0]);
    return len;
  });
  wrap(assert,"compareArray",(f,x,args) => {
    note("compare");
    s.compared = args;
    return apply(f,x,args);
  });
  wrap(globalThis,"$DONE",(f,x,args) => {
    note("done");
    const value = apply(f,x,args);
    // Probe the pending promise only after the harness has already reported.
    const settlement = () => { s.pendingSettled = true; };
    apply(then,s.held,[settlement,settlement]);
    apply(then,Promise.resolve(),[() => { s.marker = true; }]);
    return value;
  });
  return s;
})()`, {filename:"inspect-erm-discard.js"});

export function monitorErmDiscard(ctx,path) {
  assert.ok(cases.has(path), path);
  const s = install.runInContext(ctx,{timeout:1000});
  return result => {
    assert.equal(result, undefined, path);
    assert.deepEqual([...s.events],
      ["allocate","use","dispose","sync","returned","fulfilled","push42","push43","compare","done"], path);
    for (const k of ["methodOK","useOK","invocationOK","closeOK","undefined","marker"])
      assert.equal(s[k], true, path + " " + k);
    assert.deepEqual(Reflect.ownKeys(s.capability), ["promise","resolve","reject"], path);
    assert.equal(s.capability.promise, s.held, path);
    assert.equal(typeof s.capability.resolve, "function", path);
    assert.equal(typeof s.capability.reject, "function", path);
    assert.notEqual(s.capability.resolve, s.capability.reject, path);
    assert.equal(s.resource, s.used, path);
    assert.equal(s.sync, s.held, path);
    assert.equal(s.pendingSettled, false, path);
    assert.equal(types.isPromise(s.held), true, path);
    assert.equal(types.isPromise(s.close), true, path);
    assert.notEqual(s.close, s.held, path);
    assert.equal(s.writes.length, 2, path);
    assert.equal(s.compared.length, 2, path);
    assert.notEqual(s.compared[0], s.compared[1], path);
    for (const i of [0,1]) {
      assert.deepEqual([...s.compared[i]], [42,43], path);
      assert.equal(s.writes[i].x, s.compared[0], path);
      assert.deepEqual([...s.writes[i].args], [42+i], path);
      assert.equal(s.writes[i].len, i+1, path);
    }
  };
}
