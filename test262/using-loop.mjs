// Observe only the second realm.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { watchUsingTrials } from "./using-throw.mjs";

const scripts = new Map([
  ["test/language/statements/await-using/initializer-Symbol.asyncDispose-called-at-end-of-each-iteration-of-forofstatement.js",["64059898693bdb201762b5193cc62a66ab0389119f430e2821baea2cb12d7292",true,true,true]],
  ["test/language/statements/await-using/initializer-Symbol.asyncDispose-called-at-end-of-forstatement.js",["0f064fda2c8929d58b5187388ea282121c29e2db947abb7820fec4c6fb179eab",true,false,true]],
  ["test/language/statements/await-using/initializer-Symbol.dispose-called-at-end-of-each-iteration-of-forofstatement.js",["bc99d3a2a888cfd54de1bdc9dd9dec3c2ca16faf0c9e604025b8044d866f0cd3",true,true,false]],
  ["test/language/statements/await-using/initializer-Symbol.dispose-called-at-end-of-forstatement.js",["0f064fda2c8929d58b5187388ea282121c29e2db947abb7820fec4c6fb179eab",true,false,true]],
  ["test/language/statements/using/initializer-disposed-at-end-of-each-iteration-of-forofstatementjs",["29fc36428c2c48ea3973483b435543718b19bd861262049275c25184aab1c439",false,true,false]],
  ["test/language/statements/using/initializer-disposed-at-end-of-forstatement.js",["f3e783846ca57ccf377d352ff9ed64e875f98aa10559333d5907c6dbec9b5798",false,false,false]],
]);

export function usingLoopSite(path) {
  const spec = scripts.get(path);
  if (spec) return spec[1] ? "usingLoopAsync" : "usingLoop";
}

export function usingLoopMetadata(row,profile) {
  assert.equal(usingLoopSite(row.path),profile,row.path);
  assert.ok(scripts.has(row.path),row.path);
  const [digest,async] = scripts.get(row.path);
  assert.equal(row.sha256,digest,row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.features],
    ["positive",null,["sloppy","strict"],["explicit-resource-management"]],row.path);
  assert.deepEqual(row.flags,async ? ["async"] : [],row.path);
  assert.deepEqual(row.includes,async ? ["asyncHelpers.js"] : [],row.path);
  assert.deepEqual(row.harness,async ? ["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"] :
    ["assert.js","sta.js"],row.path);
  return true;
}


const generator = new Script("Object.getPrototypeOf((function* (){}).prototype)",
  {filename:"using-loop-intrinsics.js"});

export function monitorUsingLoop(ctx,path,profile) {
  assert.equal(usingLoopSite(path),profile,path);
  const [,async,iterator,direct] = scripts.get(path);
  const {realm,log,watch} = watchUsingTrials(ctx,path,async);
  const seen = [];
  let yielded, cursor;
  if (iterator) {
    const proto = generator.runInContext(ctx,{timeout:1000});
    watch(proto,"next",(original,self,args)=>{
      assert.equal(args.length,0,path);
      if (cursor) {
        assert.equal(self,cursor,path);
        assert.equal(yielded.disposed,true,path);
        log.push("resume");
      } else cursor = self;
      const result = Reflect.apply(original,self,args);
      if (yielded) {
        assert.equal(result.done,true,path);
        assert.equal(result.value,undefined,path);
        log.push("completed");
      } else {
        assert.equal(result.done,false,path);
        yielded = result.value;
        assert.equal(yielded.disposed,false,path);
        log.push("yield");
        // Capture must occur after IteratorValue returns this object.
        const key = direct ? realm.asyncDispose : realm.dispose;
        if (async && !direct) assert.equal(yielded[realm.asyncDispose],undefined,path);
        watch(yielded,key,(method,receiver,params)=>{
          assert.equal(receiver,yielded,path);
          assert.equal(params.length,0,path);
          assert.equal(receiver.disposed,false,path);
          log.push("dispose");
          const value = Reflect.apply(method,receiver,params);
          assert.equal(receiver.disposed,true,path);
          if (direct) assert.equal(Object.getPrototypeOf(value),realm.promise,path);
          else assert.equal(value,undefined,path);
          return value;
        });
      }
      return result;
    });
  }
  watch(ctx.assert,"sameValue",(fn,self,args)=>{
    assert.equal(args.length,3,path);
    assert.equal(typeof args[2],"string",path);
    assert.equal(args[0],args[1],path);
    seen.push(args[0]);
    log.push("checked");
    return Reflect.apply(fn,self,args);
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.deepEqual(seen,iterator ? [false,false,true] : [false,true],path);
    const expected = async ? ["begin"] : [];
    if (iterator) expected.push("yield","dispose");
    if (async) expected.push("returned");
    if (iterator) expected.push("resume","completed");
    expected.push(...seen.map(()=>"checked"));
    if (async) expected.push("done");
    assert.deepEqual(log,expected,path);
    if (!async) {
      assert.equal(ctx.resource.disposed,true,path);
      if (iterator) {
        assert.equal(ctx.resource,yielded,path);
        assert.deepEqual([ctx.wasDisposedBeforeIteration,ctx.wasDisposedBeforeBody,
          ctx.wasDisposedAfterIteration],seen,path);
      } else {
        assert.equal(ctx.i,1,path);
        assert.equal(ctx.wasDisposedInForStatement,false,path);
      }
    }
  };
}
