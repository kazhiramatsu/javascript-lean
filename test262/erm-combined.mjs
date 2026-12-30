import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/explicit-resource-management/call-dispose-methods.js",{"sha256":"2229c4fa3a513751e2d9681d65f34fb3d2a4178adc2cbf1247eb3f360bd37c72","kind":"combined","probes":9,"profile":"ermCombined"}],
]);


function monitor(ctx,{path},_mode,{probes}) {
  const noErrors = noFailure(ctx,path);
  const saved = [], writes = [], arrays = [], calls = [], events = [];
  const proto = new Script("Object.getPrototypeOf(Object.getPrototypeOf((function*(){})()))")
    .runInContext(ctx,{timeout:1000});
  function hook(o,k,apply) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    saved.push([o,k,d]);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,{apply})});
  }
  hook(ctx.Array.prototype,"push",(fn,x,args) => {
    assert.equal(args.length,1,path);
    const n = Reflect.apply(fn,x,args);
    events.push("push");
    writes.push([x,n,args[0]]);
    return n;
  });
  hook(ctx.assert,"compareArray",(fn,x,args) => {
    const out = Reflect.apply(fn,x,args);
    assert.equal(args.length,2,path);
    arrays.push(args);
    events.push("check");
    return out;
  });
  hook(proto,"next",(fn,x,args) => {
    assert.equal(args.length,0,path);
    events.push("next");
    const r = Reflect.apply(fn,x,args);
    calls.push([x,r]);
    events.push(r.done ? "done" : "yield");
    return r;
  });
  let errors = 0;
  hook(ctx.assert,"throws",(fn,x,args) => {
    assert.equal(args.length,3,path);
    const [expected,candidate,msg] = args;
    assert.equal(expected,ctx.TypeError,path);
    assert.equal(candidate,ctx.TestUsingWithoutDisposeMethod,path);
    assert.equal(msg,"No dispose method",path);
    const observe = new Proxy(candidate,{apply(f,o,a) {
      try { Reflect.apply(f,o,a); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),expected.prototype,path);
        assert.equal(e.constructor,expected,path);
        errors++;
        events.push("TypeError");
        throw e;
      }
      assert.fail(path);
    }});
    return Reflect.apply(fn,x,[expected,observe,msg]);
  });
  return result => {
    try {
      noErrors();
      assert.equal(result,undefined,path);
      assert.equal(errors,1,path);
      assert.equal(calls.length,2,path);
      const [[one,yielded],[two,finished]] = calls;
      assert.equal(one,two,path);
      assert.equal(Object.getPrototypeOf(one),ctx.gen.prototype,path);
      assert.equal(Object.getPrototypeOf(ctx.gen.prototype),proto,path);
      assert.notEqual(yielded,finished,path);
      for (const r of [yielded,finished]) {
        assert.equal(Object.getPrototypeOf(r),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(r),["value","done"],path);
        for (const k of ["value","done"]) {
          const d = Object.getOwnPropertyDescriptor(r,k);
          assert.ok(d.writable && d.configurable && d.enumerable,path);
        }
      }
      assert.equal(yielded.done,false,path);
      assert.equal(yielded.value.value,1,path);
      assert.equal(typeof yielded.value[ctx.Symbol.dispose],"function",path);
      assert.equal(finished.done,true,path);
      assert.equal(finished.value,undefined,path);
      const expected = [
        [43,42],[0,1,2,3],["0","1","2"],[0,1,2],[43,42],[42,43],[42],[42,43]
      ];
      assert.equal(arrays.length,expected.length,path);
      assert.equal(probes,arrays.length+errors,path);
      assert.equal(writes.length,expected.flat().length,path);
      assert.equal(new Set(arrays.flatMap(a=>[...a])).size,2*arrays.length,path);
      const sequence = [];
      for (const [i,[x,y]] of arrays.entries()) {
        assert.deepEqual([...x],expected[i],path);
        assert.deepEqual([...y],expected[i],path);
        const log = writes.filter(([dest])=>dest===x).map(([,n,v])=>[n,v]);
        assert.deepEqual(log,expected[i].map((v,n)=>[n+1,v]),path);
        if (i===5) sequence.push("next","yield","next","push","done","push");
        else for (const _ of expected[i]) sequence.push("push");
        sequence.push("check");
      }
      sequence.push("TypeError");
      assert.deepEqual(events,sequence,path);
      const scope = new Script("({baseClass,subClass,staticBlockClass,values})")
        .runInContext(ctx,{timeout:1000});
      assert.equal(Object.getPrototypeOf(scope.subClass),scope.baseClass,path);
      assert.equal(Object.getPrototypeOf(scope.subClass.prototype),scope.baseClass.prototype,path);
      assert.equal(Object.getPrototypeOf(scope.staticBlockClass.prototype),ctx.Object.prototype,path);
      assert.equal(scope.values.length,0,path);
    } finally {
      for (const [o,k,d] of saved.reverse()) Object.defineProperty(o,k,d);
    }
  };
}
export const ermCombined = makeObserver(cases,monitor);
