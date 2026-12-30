import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/explicit-resource-management/disposable-stack-move.js",{"sha256":"027034495cbbd53f27987cfdd1a98345ade83995f7b32bad957e09fdd6b26e72","kind":"move","probes":3,"profile":"ermSync"}],
  ["test/staging/explicit-resource-management/using-with-null-or-undefined.js",{"sha256":"498aa2ceae05ca32cec5a94ab806b31e90e3ca07b899d878193b7b816c124b8b","kind":"absent","probes":2,"profile":"ermSync"}],
]);

function monitor(ctx,{path},_mode,{kind,probes}) {
  const proto = ctx.DisposableStack.prototype;
  const get = Object.getOwnPropertyDescriptor(proto, "disposed").get;
  const closed = x => Reflect.apply(get,x,[]);
  const saved = [], calls = [], writes = [], comparisons = [], moves = [], clients = [];
  const noErrors = noFailure(ctx,path);
  function trap(o,k,apply) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    saved.push([o,k,d]);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,{apply})});
  }
  trap(ctx.Array.prototype,"push",(fn,x,args) => {
    const n = Reflect.apply(fn,x,args);
    writes.push({x,args,n});
    calls.push("push"+args[0]);
    return n;
  });
  trap(proto,"use",(fn,x,args) => {
    assert.equal(closed(x),false,path);
    assert.equal(args.length,1,path);
    const r = args[0], expected = 1 + (clients.length % 2);
    assert.equal(r.value,expected,path);
    trap(r,ctx.Symbol.dispose,(code,receiver,values) => {
      assert.equal(receiver,r,path);
      assert.equal(values.length,0,path);
      calls.push("callback"+expected);
      return Reflect.apply(code,receiver,values);
    });
    const answer = Reflect.apply(fn,x,args);
    assert.equal(answer,r,path);
    calls.push("use"+expected);
    clients.push(x);
    return answer;
  });
  trap(proto,"move",(fn,x,args) => {
    assert.equal(args.length,0,path);
    if (closed(x)) {
      try { Reflect.apply(fn,x,args); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),ctx.ReferenceError.prototype,path);
        calls.push("closed");
        throw e;
      }
      assert.fail(path);
    }
    const y = Reflect.apply(fn,x,args);
    assert.equal(closed(x),true,path);
    assert.equal(closed(y),false,path);
    assert.notEqual(x,y,path);
    assert.equal(Object.getPrototypeOf(y),proto,path);
    moves.push([x,y]);
    calls.push("move");
    return y;
  });
  trap(proto,"dispose",(fn,x,args) => {
    assert.equal(args.length,0,path);
    calls.push(closed(x)?"again":"dispose");
    if (moves.length) assert.equal(x,closed(x)?moves[0][0]:moves[0][1],path);
    const out = Reflect.apply(fn,x,args);
    assert.equal(out,undefined,path);
    assert.equal(closed(x),true,path);
    return out;
  });
  for (const k of ["compareArray","notSameValue","throws"]) trap(ctx.assert,k,(fn,x,args) => {
    if (k==="throws") assert.equal(args[0],ctx.ReferenceError,path);
    if (k==="notSameValue") {
      assert.equal(args[0],moves[1][0],path);
      assert.equal(args[1],moves[1][1],path);
    }
    if (k==="compareArray") comparisons.push(args);
    const out = Reflect.apply(fn,x,args);
    calls.push(k);
    return out;
  });
  return result => {
    try {
      noErrors();
      assert.equal(result,undefined,path);
      assert.deepEqual(calls,kind==="absent" ? ["push42","compareArray","push42","compareArray"] :
        ["dispose","closed","throws","use1","use2","move","dispose","callback2","push43",
         "callback1","push42","again","compareArray","use1","use2","move","notSameValue"],path);
      assert.equal(writes.length,2,path);
      assert.equal(comparisons.length+(kind==="move"?2:0),probes,path);
      if (kind==="move") {
        assert.equal(moves.length,2,path);
        assert.equal(new Set(moves.flat()).size,4,path);
        for (const [i,x] of clients.entries()) assert.equal(x,moves[i>>1][0],path);
        assert.equal(closed(moves[0][1]),true,path);
        assert.equal(closed(moves[1][1]),false,path);
      } else assert.notEqual(writes[0].x,writes[1].x,path);
      for (const [i,w] of writes.entries()) {
        const expected = kind==="move"?[43,42]:[42];
        const [actual,other] = comparisons[kind==="move"?0:i];
        assert.equal(w.x,actual,path);
        assert.notEqual(actual,other,path);
        assert.equal(w.n,kind==="move"?i+1:1,path);
        assert.deepEqual([...w.args],[expected[w.n-1]],path);
        assert.deepEqual([...actual],expected,path);
        assert.deepEqual([...other],expected,path);
      }
    } finally {
      for (const [obj,k,d] of saved.reverse()) Object.defineProperty(obj,k,d);
    }
  };
}
export const ermSync = makeObserver(cases,monitor);
