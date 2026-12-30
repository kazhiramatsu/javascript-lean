import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { requireAsyncSelfHelpers } from "./harness-async-self.mjs";

export const harnessDoneProfile = path => cases.get(path)?.profile;

const cases = new Map([
  ["test/harness/asyncHelpers-asyncTest-returns-undefined.js",{"sha256":"7cd846f45a942f114f49af12c4374028194e8e51b6450743673a34ac6453d698","kind":"returns","probes":5,"profile":"asyncHarnessDone"}],
  ["test/harness/asyncHelpers-asyncTest-then-rejects.js",{"sha256":"9f18dc8923f81bef84112db98ae8aa4719235baf0a763ae3a3a9fb92c64c8739","kind":"reject","probes":0,"profile":"asyncHarnessDoneArray"}],
  ["test/harness/asyncHelpers-asyncTest-then-resolves.js",{"sha256":"14ca34c27bd486794a99eff72c93823e2a1a741c90d4245716b03b9a5a9d4637","kind":"resolve","probes":10,"profile":"asyncHarnessDone"}],
]);


export function requireAsyncReport(harness,array=false) {
  requireAsyncSelfHelpers(harness,array);
  assert.equal(sha256(harness.get("doneprintHandle.js")),
    "01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add");
}

export function harnessDoneMetadata(row,profile,source,harness) {
  if (profile !== "asyncHarnessDone" && profile !== "asyncHarnessDoneArray") return null;
  const array = profile === "asyncHarnessDoneArray";
  const plan = cases.get(row.path);
  assert.equal(plan?.profile, profile, row.path);
  assert.equal(row.sha256, plan.sha256, row.path);
  assert.equal(sha256(source), plan.sha256, row.path);
  assert.deepEqual(row.flags, ["async"], row.path);
  assert.deepEqual(row.modes, ["sloppy","strict"], row.path);
  assert.deepEqual(row.features, [], row.path);
  assert.deepEqual(row.includes,array ? ["asyncHelpers.js","compareArray.js"] : ["asyncHelpers.js"],row.path);
  requireAsyncReport(harness,array);
  return plan;
}

// Keep native reactions and their function targets in the test realm. Install
// the replacement probe only after the Script has saved the host callback.
const watch = new Script(`
  (trace,call,returned,compare) => {
    const real = $DONE = new Proxy($DONE,{
      apply(fn,self,args) {
        trace("host");
        return Reflect.apply(fn,self,args);
      }
    });
    let replacement;
    asyncTest = new Proxy(asyncTest,{
      apply(fn,self,args) {
        trace("enter");
        if (!replacement) {
          replacement = $DONE = new Proxy($DONE,{
            apply(cb,receiver,inner) {
              trace("call");
              call(inner);
              return Reflect.apply(cb,receiver,inner);
            }
          });
        }
        const result = Reflect.apply(fn,self,args);
        returned(result);
        trace("leave");
        return result;
      }
    });
    if (typeof assert.compareArray === "function") {
      assert.compareArray = new Proxy(assert.compareArray,{
        apply(fn,self,args) {
          trace("compare");
          compare(args);
          return Reflect.apply(fn,self,args);
        }
      });
    }
    return { real, TypeError, replacement: () => replacement };
  }
`, {filename:"harness-done-trace.js"});

const readArray = new Script("[someObject,rejectionValues]",{filename:"harness-done-array.js"});

export function monitorHarnessDone(ctx,path,plan) {
  const events = [], calls = [], returns = [], arrays = [];
  const hooks = watch.runInContext(ctx,{timeout:1000})(event=>events.push(event),
    xs=>calls.push([...xs]), value=>returns.push(value), xs=>arrays.push([...xs]));
  return result => {
    assert.ok(types.isPromise(result),path);
    assert.equal(ctx.realDone,hooks.real,path);
    assert.equal(ctx.$DONE,hooks.replacement(),path);
    assert.notEqual(ctx.$DONE,hooks.real,path);
    const n = plan.kind === "returns" ? 4 : 5;
    assert.equal(calls.length,n,path);
    assert.deepEqual(returns,Array(n).fill(undefined),path);
    const immediate = ["enter","call","leave"];
    const deferred = ["enter","leave","call"];
    if (plan.kind === "returns") {
      assert.deepEqual(events,[...immediate,...immediate,"enter","leave","enter","leave",
        "call","call","host"],path);
      assert.deepEqual(calls.map(x=>x.length),[1,1,0,1],path);
      assert.equal(calls[0][0].constructor,ctx.Test262Error,path);
      assert.equal(calls[0][0].message,"asyncTest called with non-function argument",path);
      assert.equal(calls[1][0].constructor,hooks.TypeError,path);
      assert.equal(calls[3][0].constructor,ctx.Test262Error,path);
      assert.equal(calls[3][0].message,"oh no",path);
      assert.notEqual(calls[0][0],calls[3][0],path);
      assert.equal(ctx.doneCalls,4,path);
      assert.equal(arrays.length,0,path);
      return;
    }
    const record = plan.kind === "reject";
    assert.deepEqual(events,[...deferred,...deferred,...deferred,...deferred,...immediate,
      ...(record ? ["compare"] : []),"host"],path);
    if (record) {
      const [shared,log] = readArray.runInContext(ctx,{timeout:1000});
      const expected = [null,shared,"hi",10,true];
      assert.equal(typeof shared,"object",path);
      assert.notEqual(shared,null,path);
      assert.equal(arrays.length,1,path);
      assert.equal(arrays[0].length,2,path);
      assert.equal(arrays[0][0],log,path);
      assert.notEqual(arrays[0][1],log,path);
      assert.equal(arrays[0][1].length,n,path);
      assert.equal(log.length,n,path);
      for (let i=0;i<n;i++) {
        assert.equal(calls[i].length,1,path);
        assert.equal(calls[i][0],expected[i],path);
        assert.equal(log[i],expected[i],path);
        assert.equal(arrays[0][1][i],expected[i],path);
      }
    } else {
      assert.deepEqual(calls,[[],[],[],[],[]],path);
      assert.equal(ctx.doneCalls,5,path);
      assert.equal(arrays.length,0,path);
    }
  };
}
