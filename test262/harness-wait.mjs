import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { requireAsyncReport } from "./harness-done.mjs";

const cases = new Map([
  ["test/harness/asyncHelpers-throwsAsync-func-never-settles.js",{"sha256":"7d0fe4fb9b8c77ce1d4f79e191a262fc80bed4a03ae3b9f197f9503653fb36b4","kind":"pending","probes":2,"profile":"asyncHarnessThrowWait","loops":100}],
]);


export const harnessWaitProfile = path => cases.get(path)?.profile;

export function harnessWaitMetadata(row,profile,source,harness) {
  if (profile !== "asyncHarnessThrowWait") return null;
  const plan = cases.get(row.path);
  assert.equal(plan?.profile,profile,row.path);
  assert.equal(row.sha256,plan.sha256,row.path);
  assert.equal(sha256(source),plan.sha256,row.path);
  assert.deepEqual(row.flags,["async"],row.path);
  assert.deepEqual(row.modes,["sloppy","strict"],row.path);
  assert.deepEqual(row.features,[],row.path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],row.path);
  requireAsyncReport(harness);
  return plan;
}

// This is an independent inspection run. In particular no reaction is added
// to the promise being spied on and no clock is used to decide whether it ran.
const install = new Script(`
  (() => {
    const state = { rows:[], empty:[], seeds:[], host:$DONE, calls:0, callbacks:0 };
    const apply = Reflect.apply;
    Promise.resolve = new Proxy(Promise.resolve,{
      apply(fn,self,args) {
        const answer = apply(fn,self,args);
        state.seeds.push({self,args,answer});
        return answer;
      }
    });
    Promise.prototype.then = new Proxy(Promise.prototype.then,{
      apply(fn,self,args) {
        const answer = apply(fn,self,args);
        state.rows.push({self,args,answer});
        return answer;
      }
    });
    assert.throwsAsync = new Proxy(assert.throwsAsync,{
      apply(fn,self,args) {
        state.calls++;
        const [ctor,callback] = args;
        state.arity = args.length;
        state.ctor = ctor;
        const wrapped = new Proxy(callback,{
          apply(cb,receiver,values) {
            state.callbacks++;
            state.callbackArity = values.length;
            const obj = apply(cb,receiver,values);
            state.returned = obj;
            obj.then = new Proxy(obj.then,{
              apply(then,target,pair) {
                const answer = apply(then,target,pair);
                state.empty.push({target,pair,answer});
                return answer;
              }
            });
            return obj;
          }
        });
        state.promise = apply(fn,self,[ctor,wrapped]);
        return state.promise;
      }
    });
    state.Promise = Promise;
    state.TypeError = TypeError;
    return state;
  })()
`, {filename:"harness-wait-observer.js"});

export function monitorHarnessWait(ctx,path,{loops}) {
  const s = install.runInContext(ctx,{timeout:1000});
  return result => {
    assert.ok(types.isPromise(result),path);
    assert.equal(ctx.doneCalls,0,path);
    assert.equal(ctx.realDone,s.host,path);
    assert.notEqual(ctx.$DONE,s.host,path);
    assert.equal(s.calls,1,path);
    assert.equal(s.arity,2,path);
    assert.equal(s.ctor,s.TypeError,path);
    assert.equal(s.callbacks,1,path);
    assert.equal(s.callbackArity,0,path);
    assert.ok(types.isPromise(s.promise),path);
    assert.equal(s.empty.length,1,path);
    const [empty] = s.empty;
    assert.equal(empty.target,s.returned,path);
    assert.equal(empty.answer,undefined,path);
    const pair = args => {
      assert.equal(args.length,2,path);
      assert.equal(typeof args[0],"function",path);
      assert.equal(typeof args[1],"function",path);
    };
    pair(empty.pair);
    assert.notEqual(empty.pair[0],empty.pair[1],path);
    assert.equal(s.seeds.length,1,path);
    const [seed] = s.seeds;
    assert.equal(seed.self,s.Promise,path);
    assert.equal(seed.args.length,0,path);
    const rows = s.rows;
    // Five explicit registrations precede the first native assimilation.
    // The last adoption subscribes to the hundredth identity child.
    assert.equal(rows.length,loops+7,path);
    assert.equal(new Set(rows.map(row=>row.answer)).size,rows.length,path);
    for (const {self,answer} of rows) {
      assert.ok(types.isPromise(self) && types.isPromise(answer),path);
      assert.notEqual(self,answer,path);
    }
    const samePair = (i,fn) => {
      pair(rows[i].args);
      assert.equal(rows[i].args[0],fn,path);
      assert.equal(rows[i].args[1],fn,path);
    };
    pair(rows[0].args);
    assert.notEqual(rows[0].args[0],rows[0].args[1],path);
    assert.equal(rows[1].self,s.promise,path);
    samePair(1,ctx.$DONE);
    samePair(2,ctx.delay);
    assert.equal(rows[3].self,rows[2].answer,path);
    assert.equal(rows[3].args.length,1,path);
    assert.equal(typeof rows[3].args[0],"function",path);
    assert.equal(rows[4].self,rows[3].answer,path);
    samePair(4,ctx.realDone);
    assert.equal(rows[4].answer,result,path);
    assert.equal(rows[5].self,rows[0].answer,path);
    pair(rows[5].args);
    let prev = seed.answer;
    for (let i=0;i<loops;i++) {
      const row = rows[i+6];
      assert.equal(row.self,prev,path);
      assert.equal(row.args.length,0,path);
      prev = row.answer;
    }
    const adopt = rows[loops+6];
    assert.equal(adopt.self,prev,path);
    pair(adopt.args);
    assert.equal(rows.filter(row=>row.self===s.promise).length,1,path);
  };
}
