import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";
import { types } from "node:util";

const cases = new Map([
  ["test/language/statements/for-of/head-await-using-bound-names-fordecl-tdz.js",{"sha256":"af92de401be6ddc25e67a562c3d392637a4198ead4f626fffa0c539ed4cb44b4","profile":"asyncForOfUsingDraft","probe":"throwAsync","probes":1}],
  ["test/language/statements/for-of/head-await-using-fresh-binding-per-iteration.js",{"sha256":"33beffff5aac61f577496deaa9868cae956454f110aa7f257d08c0013212bd43","profile":"moduleAsyncForOfUsingDraft","probe":"capture","probes":3}],
  ["test/language/statements/for-of/head-using-bound-names-fordecl-tdz.js",{"sha256":"b8e9ec04c8a681eaffdca022363e6e08e05b11dbd77afead8d72ac44553c2442","profile":"forOfUsingDraft","probe":"throw","probes":1}],
  ["test/language/statements/for-of/head-using-fresh-binding-per-iteration.js",{"sha256":"405e8c2c88936ce1a231227a1a5dd6c5457a73f89ac6be0060f27d19bf87f0ee","profile":"forOfUsingDraft","probe":"capture","probes":3}],
]);

export const resourceLoopFor = path => cases.get(path)?.profile;

export const observer = {
  paths: [...cases].filter(([,v]) => v.profile === "forOfUsingDraft").map(([name]) => name),
  get: path => cases.get(path),
  monitor: (ctx,row,mode,spec) => {
    assert.equal(spec,cases.get(row.path),row.path);
    assert.equal(spec.profile,"forOfUsingDraft",row.path);
    assert.ok(mode === "sloppy" || mode === "strict",row.path);
    return monitorForOfUsing(ctx,row.path);
  },
};

export function forOfUsingDraftMetadata(row,profile,source) {
  const { path } = row;
  const entry = cases.get(path);
  assert.equal(entry?.profile,profile,path);
  assert.equal(row.sha256,entry.sha256,path);
  if (source !== undefined) {
    assert.equal(createHash("sha256").update(source).digest("hex"),entry.sha256,path);
  }
  const module = profile === "moduleAsyncForOfUsingDraft";
  const asynchronous = profile === "asyncForOfUsingDraft";
  const flags = module ? ["module"] : asynchronous ? ["async"] : [];
  const includes = asynchronous ? ["asyncHelpers.js"] : [];
  const extra = asynchronous ? ["doneprintHandle.js",...includes] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,flags,module ? ["module"] : ["sloppy","strict"],includes,
      ["assert.js","sta.js",...extra]],path);
  assert.ok(row.features.includes("explicit-resource-management"),path);
}

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

export function monitorForOfUsing(ctx,path) {
  const spec = cases.get(path);
  assert.ok(spec,path);
  const asyncScript = spec.profile === "asyncForOfUsingDraft";
  const module = spec.profile === "moduleAsyncForOfUsingDraft";
  const realm = inspect(ctx,`({
    ReferenceError, fn:Function.prototype, asyncFn:Object.getPrototypeOf(async function(){}),
    promise:Promise.prototype, sync:Symbol.dispose, async:Symbol.asyncDispose,
    plain:Object.prototype
  })`);
  const key = asyncScript || module ? realm.async : realm.sync;
  assert.equal(typeof key,"symbol",path);
  const calls = [];
  function watch(obj,name) {
    const original = obj[name];
    assert.equal(typeof original,"function",path);
    obj[name] = new Proxy(original,{
      apply(fn,self,args) {
        const record = { name,args };
        calls.push(record);
        record.result = Reflect.apply(fn,self,args);
        return record.result;
      }
    });
  }
  if (asyncScript) {
    watch(ctx,"asyncTest");
    watch(ctx.assert,"throwsAsync");
    watch(ctx,"$DONE");
  } else if (spec.probe === "throw") {
    watch(ctx.assert,"throws");
  } else {
    watch(ctx.assert,"sameValue");
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(calls.length,spec.probes+(asyncScript ? 2 : 0),path);
    if (spec.probe !== "capture") {
      if (asyncScript) {
        const [entry,,done] = calls;
        assert.equal(entry.name,"asyncTest",path);
        assert.equal(entry.args.length,1,path);
        assert.equal(Object.getPrototypeOf(entry.args[0]),realm.asyncFn,path);
        assert.equal(entry.result,undefined,path);
        assert.equal(done.name,"$DONE",path);
        assert.equal(done.args.length,0,path);
        assert.equal(done.result,undefined,path);
      }
      const thrown = calls[asyncScript ? 1 : 0];
      assert.equal(thrown.name,asyncScript ? "throwsAsync" : "throws",path);
      assert.equal(thrown.args.length,2,path);
      assert.equal(thrown.args[0],realm.ReferenceError,path);
      assert.equal(typeof thrown.args[1],"function",path);
      assert.equal(Object.getPrototypeOf(thrown.args[1]),asyncScript ? realm.asyncFn : realm.fn,path);
      if (asyncScript) {
        assert.ok(types.isPromise(thrown.result),path);
        assert.equal(Object.getPrototypeOf(thrown.result),realm.promise,path);
      } else assert.equal(thrown.result,undefined,path);
      return;
    }
    const objects = new Set(), methods = new Set();
    for (const [i,c] of calls.entries()) {
      assert.equal(c.name,"sameValue",path);
      assert.equal(c.result,undefined,path);
      assert.equal(c.args.length,3,path);
      const [actual,expected,message] = c.args;
      assert.equal(actual,expected,path);
      assert.equal(message,"`f["+i+"]()` returns `obj"+(i+1)+"`",path);
      assert.equal(Object.getPrototypeOf(actual),realm.plain,path);
      assert.deepEqual(Reflect.ownKeys(actual),[key],path);
      const d = Object.getOwnPropertyDescriptor(actual,key);
      assert.equal(typeof d.value,"function",path);
      assert.equal(Object.getPrototypeOf(d.value),module ? realm.asyncFn : realm.fn,path);
      assert.deepEqual([d.writable,d.enumerable,d.configurable],[true,true,true],path);
      objects.add(actual);
      methods.add(d.value);
    }
    assert.equal(objects.size,3,path);
    assert.equal(methods.size,3,path);
    if (!module) {
      const [i,fs,...values] = inspect(ctx,"[i,f,obj1,obj2,obj3]");
      assert.equal(i,3,path);
      assert.equal(fs.length,3,path);
      assert.equal(new Set(fs).size,3,path);
      for (const [index,obj] of values.entries()) {
        assert.equal(fs[index](),obj,path);
        assert.equal(calls[index].args[0],obj,path);
      }
      assert.equal(inspect(ctx,"typeof x"),"undefined",path);
    }
  };
}
