// The monitor intercepts the harness in the same way as from-helpers.
// Async disposal, return, Promise, then and the original assertion
// callbacks retain their realm identities and implementations.
import assert from "node:assert/strict";
import { createContext, Script } from "node:vm";
import { createHash } from "node:crypto";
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

export const disposeDifference = root + "invokes-return.js";
export const disposeFailure = "Expected SameValue(«1», «0») to be true";

const digest = value => createHash("sha256").update(value).digest("hex");
const helperDigests = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["doneprintHandle.js","01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add"],
  ["asyncHelpers.js","9132aa08e6814bc5b2a573b0ea49f1e20621be1c3ed95e447a2a2407c983ddd5"],
]);

// Preserve the original harness on the first run. In a separate realm
// check the two assertions, the failure identity and its delivery to $DONE.
// A third realm distinguishes an absent argument from explicit undefined.
export function observeDisposeDifference({row,source,profile},harness) {
  assert.equal(row.path,disposeDifference);
  asyncDisposeMetadata(row,profile);
  assert.equal(digest(source),row.sha256,row.path);
  const helpers = row.harness.map(name => {
    const text = harness.get(name);
    assert.equal(digest(text),helperDigests.get(name),name);
    return new Script(text,{filename:"harness/"+name});
  });
  const fresh = globals => createContext(globals,{
    microtaskMode:"afterEvaluate", codeGeneration:{strings:false,wasm:false},
  });
  const opts = {timeout:1000};
  for (const mode of row.modes) {
    const prefix = mode === "strict" ? '"use strict";\n' : "";
    const body = new Script(prefix + source,{filename:row.path});
    for (const inspect of [false,true]) {
      const prints = [], calls = [], failures = [], done = [];
      const ctx = fresh({print:value=>prints.push(value)});
      for (const helper of helpers) helper.runInContext(ctx,opts);
      if (inspect) {
        ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
          calls.push(Array.from(args));
          try { return Reflect.apply(fn,self,args); }
          catch (error) { failures.push(error); throw error; }
        }});
        ctx.$DONE = new Proxy(ctx.$DONE,{apply(fn,self,args) {
          done.push(args);
          return Reflect.apply(fn,self,args);
        }});
      }
      assert.equal(body.runInContext(ctx,opts),undefined);
      assert.deepEqual(prints,["Test262:AsyncTestFailure:Test262Error: Test262Error: "+disposeFailure]);
      if (inspect) {
        assert.deepEqual(calls,[[true,true],[1,0]]);
        assert.equal(failures.length,1);
        assert.equal(failures[0].constructor,ctx.Test262Error);
        assert.ok(failures[0] instanceof ctx.Test262Error);
        assert.equal(failures[0].message,disposeFailure);
        assert.deepEqual(done.map(row=>row.length),[1]);
        assert.equal(done[0][0],failures[0]);
      }
    }
    const calls = [];
    const ctx = fresh({report:(...values)=>calls.push(values)});
    new Script(prefix + `
      const proto = Object.getPrototypeOf(Object.getPrototypeOf((async function*(){}).prototype));
      const it = Object.create(proto);
      it.return = async function () {
        report(this === it,arguments.length,arguments[0] === undefined);
        return {done:true};
      };
      it[Symbol.asyncDispose]().then(x=>report(x),e=>report(false,e));
    `).runInContext(ctx,opts);
    assert.deepEqual(calls,[[true,1,true],[undefined]]);
  }
  return row.modes.length;
}
