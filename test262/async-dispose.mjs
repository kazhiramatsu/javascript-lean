// The monitor intercepts the harness in the same way as from-helpers.
// Async disposal, return, Promise, then and the original assertion
// callbacks retain their realm identities and implementations.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { types } from "node:util";

const root = "test/built-ins/AsyncIteratorPrototype/Symbol.asyncDispose/";
const cases = new Map([
  ["invokes-return.js",{key:null,sha256:"e377810769a55f19f5629c0f641bf7b145936a32460eadd76807ac1c58619bfb"}],
  ["throw-rejected-return.js",{key:"returnCount",sha256:"8ed38befb8bceac7efe62899e839dcbe67c390100acc9105006d2bc19d6f14cf"}],
  ["throw-return-getter.js",{key:"returnGetCount",sha256:"97a47025ed2f0301b95441a190371807e2e6e291ceedb86de68301264390372d"}],
  ["throw-return.js",{key:"returnCount",sha256:"f7693f245ced317faca344234362a295a7f8f70c5dc536b60342c5ad9b470e9d"}],
]);

export function disposeSite(path) {
  if (!path.startsWith(root)) return;
  const name = path.slice(root.length);
  if (cases.has(name)) return "asyncDisposeReturn";
  if (["length.js","name.js","prop-desc.js"].includes(name)) return "asyncDisposeDescriptor";
  if (["return-val.js","is-function.js"].includes(name)) return "asyncDisposeSurface";
}

function subject(path,profile) {
  assert.equal(profile,"asyncDisposeReturn",path);
  assert.ok(path.startsWith(root),path);
  const c = cases.get(path.slice(root.length));
  assert.ok(c,path);
  return c;
}

export function asyncDisposeMetadata(row,profile) {
  assert.equal(disposeSite(row.path),profile,row.path);
  if (profile !== "asyncDisposeReturn") {
    const includes = profile === "asyncDisposeDescriptor" ? ["propertyHelper.js"] : [];
    assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features],
      ["positive",null,[],["sloppy","strict"],["explicit-resource-management"]],row.path);
    assert.deepEqual(row.includes,includes,row.path);
    assert.deepEqual(row.harness,["assert.js","sta.js",...includes],row.path);
    return true;
  }
  const c = subject(row.path,profile);
  assert.deepEqual([row.sha256,row.phase,row.type,row.flags,row.modes,row.features],
    [c.sha256,"positive",null,["async"],["sloppy","strict"],["explicit-resource-management"]],row.path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],row.path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],row.path);
  return true;
}

const inspect = new Script(`(() => {
  const owner = Object.getPrototypeOf(Object.getPrototypeOf((async function*(){}).prototype));
  return {
    owner, dispose:owner[Symbol.asyncDispose], key:Symbol.asyncDispose,
    method:Function.prototype, asyncFn:Object.getPrototypeOf(async function(){}),
    promise:Promise.prototype
  };
})()`,{filename:"async-dispose-intrinsics.js"});
const returned = new Script(`Object.getOwnPropertyDescriptor(obj,"return")`,
  {filename:"async-dispose-return.js"});

export function monitorAsyncDispose(ctx,path,profile) {
  const { key } = subject(path,profile);
  const realm = inspect.runInContext(ctx,{timeout:1000});
  assert.equal(typeof realm.dispose,"function",path);
  const trace = [];
  function count() { return key ? ctx[key] : undefined; }
  function watch(object,name) {
    const original = object[name];
    assert.equal(typeof original,"function",path);
    object[name] = new Proxy(original,{apply(fn,receiver,args) {
      const call = {name,before:count(),args};
      trace.push(call);
      call.result = Reflect.apply(fn,receiver,args);
      call.after = count();
      return call.result;
    }});
  }
  watch(ctx,"asyncTest");
  watch(ctx.assert,"sameValue");
  watch(ctx.assert,"throwsAsync");
  watch(ctx,"$DONE");
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(realm.owner[realm.key],realm.dispose,path);
    assert.deepEqual(trace.map(entry=>entry.name),
      key ? ["asyncTest","throwsAsync","sameValue","$DONE"]
          : ["asyncTest","sameValue","sameValue","$DONE"],path);
    const [start,second,third,done] = trace;
    assert.equal(start.args.length,1,path);
    assert.equal(Object.getPrototypeOf(start.args[0]),realm.asyncFn,path);
    assert.equal(start.result,undefined,path);
    assert.deepEqual([start.before,start.after,count()],key ? [0,1,1]
      : [undefined,undefined,undefined],path);
    if (key) {
      const descriptor = returned.runInContext(ctx,{timeout:1000});
      const isGetter = key === "returnGetCount";
      assert.equal(typeof (isGetter ? descriptor.get : descriptor.value),"function",path);
      assert.equal(descriptor.enumerable,true,path);
      assert.equal(descriptor.configurable,true,path);
      assert.equal(second.args.length,3,path);
      assert.equal(second.args[0],ctx.CatchError,path);
      assert.equal(Object.getPrototypeOf(second.args[0]),realm.method,path);
      assert.equal(Object.getPrototypeOf(second.args[1]),realm.method,path);
      assert.equal(second.args[2],"Promise should be rejected",path);
      assert.deepEqual([second.before,second.after,third.before,third.after],[0,1,1,1],path);
      assert.ok(types.isPromise(second.result),path);
      assert.equal(Object.getPrototypeOf(second.result),realm.promise,path);
      assert.deepEqual(Array.from(third.args),[1,1],path);
    } else {
      assert.deepEqual(Array.from(second.args),[true,true],path);
      assert.deepEqual(Array.from(third.args),[0,0],path);
      assert.equal(second.result,undefined,path);
    }
    assert.equal(third.result,undefined,path);
    assert.equal(done.args.length,0,path);
    assert.equal(done.result,undefined,path);
    assert.equal(done.before,count(),path);
    assert.equal(done.after,count(),path);
  };
}
