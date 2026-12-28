import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";

const timeout = {timeout:1000};
const realm = new Script(`({
  Array, Object, Proxy, Test262Error, TypeError, promise:Promise.prototype,
  observe(p,notify) { Promise.prototype.then.call(p,
    x => notify("fulfilled",x),e => notify("rejected",e)) }
})`);
const checkpoint = new Script("void 0");

// The handlers run on the original promise's queue. Flush that queue in
// its own context so pending jobs cannot masquerade as settled promises.
export function inspectAsync(ctx,path) {
  const R = realm.runInContext(ctx,timeout);
  const watch = (o,key,apply) => { o[key] = new Proxy(o[key],{apply}); };
  function promise(p) {
    assert.ok(types.isPromise(p) && Object.getPrototypeOf(p) === R.promise,path);
    return p;
  }
  function value(p,expected = "fulfilled") {
    const rows = [];
    R.observe(promise(p),(state,v) => rows.push({state,v}));
    checkpoint.runInContext(ctx,timeout);
    assert.equal(rows.length,1,path);
    assert.equal(rows[0].state,expected,path);
    return rows[0].v;
  }
  return {R,watch,promise,value};
}
