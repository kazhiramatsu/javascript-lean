import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Array/prototype/sort/S15.4.4.11_A5_T1.js", {"profile":"arraySortAbort","tag":"direct","sha256":"48545f58176e8f987aa76d20dd4f4b6a23af6cc8c397ee15c6c1ce92778e7b82","features":[]}],
  ["test/built-ins/Array/prototype/sort/precise-comparefn-throws.js", {"profile":"arraySortAbort","tag":"third","sha256":"3250f5db41c4751ca7657af55f42c719874c0bccd2a5c72bccd873925dd433ab","features":[]}],
  ["test/built-ins/Array/prototype/toSorted/comparefn-called-after-get-elements.js", {"profile":"arraySortAbortLog","tag":"log","sha256":"78c5e24ae168d6d47d5871ed8545344cad93ce2ec838c15bcb000e6326292a49","features":["change-array-by-copy"]}],
  ["test/built-ins/Array/prototype/toSorted/comparefn-stop-after-error.js", {"profile":"arraySortAbort","tag":"twice","sha256":"1e1e6bb328094159d3fe4c3f1ddf6030f4e8269f780acbd09f2f4a1c55075665","features":["change-array-by-copy"]}],
]);
const options = new Map();
for (const name of ["arraySortAbort","arraySortAbortLog"]) {
  const helpers = new Map(scripts);
  if (name === "arraySortAbortLog") {
    helpers.set("compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d");
  }
  const includes = Array.from(helpers.keys()).slice(scripts.size);
  options.set(name,pinned(cases,new Map([[name,{
    modes:["sloppy","strict"],flags:[],includes
  }]]),helpers));
}

export const arraySortAbortPaths = [...cases.keys()];
export const arraySortAbortProfile = path => cases.get(path)?.profile;

export function validateArraySortAbort(row, profile) {
  const spec = cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  const includes = spec.tag === "log" ? ["compareArray.js"] : [];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],spec.features,includes,[...scripts.keys(),...includes]],
    row.path);
}

function after(ctx,tag,path) {
  // Do not ask for a missing element, even while inspecting the result.
  // A read on the inherited accessor would mutate the observed journal.
  if (tag === "third") {
    const [logs,count,values] = new Script("[logs,count,array]").runInContext(ctx,{timeout:1000});
    assert.equal(count,3,path);
    assert.deepEqual(Array.from(logs),["get","lolwat"],path);
    assert.equal(values.length,7,path);
    assert.deepEqual(Object.keys(values),["0","1","3","4","6"],path);
    assert.deepEqual([0,1,3,4,6].map(i=>values[i]),[undefined,3,2,undefined,1],path);
    assert.equal("2" in values,true,path);
    assert.equal("5" in values,false,path);
  }
  if (tag === "log") assert.deepEqual(Array.from(ctx.getCalls),[0,1,2],path);
  if (tag === "twice") assert.equal(ctx.called,1,path);
}

function observer(ctx,tag,path) {
  const third = tag === "third";
  const length = tag === "twice" ? 2 : 1;
  const name = tag === "twice" || tag === "log" ? "toSorted" : "sort";
  let entries = 0, exits = 0, writes = 0, problem;
  const gets = [];
  // A failure inside a watched callback must also fail outside any
  // catch or assert.throws in the source.
  function check(action) {
    try { return action(); }
    catch (e) { problem ??= e; throw e; }
  }
  function watch(fn,apply) {
    return new Proxy(fn,{apply:(target,self,args)=>apply(target,self,args)});
  }
  function watchOwn(self,i,expected,failed) {
    const d = Object.getOwnPropertyDescriptor(self,i);
    Object.defineProperty(self,i,{...d,get:watch(d.get,(fn,receiver,args)=>{
      check(()=>{
        assert.equal(receiver,self,path);
        assert.equal(args.length,0,path);
        assert.equal(i,gets.length,path);
      });
      gets.push(i);
      let value;
      try { value = Reflect.apply(fn,receiver,args); }
      catch (error) {
        check(()=>{
          assert.equal(failed,true,path);
          assert.equal(error.constructor,ctx.Test262Error,path);
        });
        reason = error;
        throw error;
      }
      check(()=>{
        assert.equal(failed,false,path);
        assert.equal(value,expected,path);
      });
      return value;
    })});
  }

  let acting, reason;
  if (third) {
    // Install before Object.defineProperty makes the inherited
    // property non-configurable. The setter must never run.
    ctx.Object.defineProperty = watch(ctx.Object.defineProperty,(fn,self,args)=>{
      const [owner,k,d] = args;
      if (owner === ctx.Object.prototype && k === "2") {
        d.set = watch(d.set,(set,receiver,xs)=>{
          writes++;
          return Reflect.apply(set,receiver,xs);
        });
        d.get = watch(d.get,(get,receiver,xs)=>{
          check(()=>{
            assert.equal(receiver,acting,path);
            assert.equal(xs.length,0,path);
          });
          gets.push(2);
          const value = Reflect.apply(get,receiver,xs);
          check(()=>assert.equal(value,4,path));
          return value;
        });
      }
      return Reflect.apply(fn,self,args);
    });
  }

  ctx.Array.prototype[name] = watch(ctx.Array.prototype[name],(fn,self,args)=>{
    const index = entries++;
    const readFail = tag === "twice" && index === 0;
    const expected = readFail ? 0 : third ? 3 : 1;
    const available = third ? [3,4,2,1] : tag === "direct" ? [1,0] : [1,2,3];
    let calls = 0;
    reason = undefined;
    acting = self;
    check(()=>{
      assert.equal(index,exits,path);
      assert.ok(index < length,path);
      assert.equal(args.length,1,path);
      if (tag === "log") {
        assert.equal(self,ctx.arrayLike,path);
        [2,1,3].forEach((n,i)=>watchOwn(self,i,n,false));
      } else if (readFail) {
        assert.equal(ctx.called,false,path);
        assert.equal(self,ctx.arrayLike,path);
        watchOwn(self,0,undefined,true);
      } else if (!third) {
        assert.deepEqual(Array.from(self),available,path);
        if (tag === "twice") assert.equal(ctx.called,0,path);
      }
    });
    args[0] = watch(args[0],(compare,receiver,pair)=>{
      calls++;
      check(()=>{
        assert.equal(receiver,undefined,path);
        assert.equal(pair.length,2,path);
        assert.ok(available.includes(pair[0]) && available.includes(pair[1]),path);
        assert.ok(calls <= expected,path);
        const reads = tag === "log" ? [0,1,2] : third ? [2] : tag === "twice" ? [0] : [];
        assert.deepEqual(gets,reads,path);
        if (tag === "log") assert.deepEqual(Array.from(ctx.getCalls),reads,path);
      });
      let result;
      try { result = Reflect.apply(compare,receiver,pair); }
      catch (error) {
        check(()=>{
          assert.equal(calls,expected,path);
          assert.equal(error.constructor,third ? ctx.Error : ctx.Test262Error,path);
          if (third) assert.equal(error.message,"lolwat",path);
          if (tag === "twice") assert.equal(ctx.called,1,path);
        });
        reason = error;
        throw error;
      }
      check(()=>{
        assert.ok(calls < expected,path);
        assert.equal(result,pair[1] - pair[0],path);
      });
      return result;
    });
    try { Reflect.apply(fn,self,args); }
    catch (error) {
      check(()=>{
        assert.ok(reason,path);
        assert.equal(error,reason,path);
        assert.equal(calls,expected,path);
        if (readFail) assert.equal(ctx.called,false,path);
      });
      exits++;
      acting = undefined;
      throw error;
    }
    return check(()=>assert.fail(path));
  });
  return result=>{
    if (problem) throw problem;
    assert.equal(result,undefined,path);
    assert.equal(entries,length,path);
    assert.equal(exits,length,path);
    assert.equal(writes,0,path);
    after(ctx,tag,path);
  };
}

export function observeArraySortAbort({row,profile,source},harness) {
  validateArraySortAbort(row,profile);
  const {verifyEval,requireSource,trace} = options.get(profile);
  assert.equal(verifyEval(row,profile,harness),false,row.path);
  const item = cases.get(row.path);
  requireSource(row,item,source);
  for (const mode of row.modes) {
    trace(row,mode,item,source,ctx=>result=>{
      assert.equal(result,undefined,row.path);
      after(ctx,item.tag,row.path);
    });
    trace(row,mode,item,source,ctx=>observer(ctx,item.tag,row.path));
  }
  return row.modes.length;
}
