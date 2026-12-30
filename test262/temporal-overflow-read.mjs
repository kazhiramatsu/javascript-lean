import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/built-ins\/Temporal\/(PlainDate|PlainDateTime|PlainTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/from\/observable-get-overflow-argument-(primitive|string-invalid)\.js$/;

export function overflowReadSite(path) {
  const match = shape.exec(path);
  if (!match) return;
  const [,family,kind] = match, series = kind === "primitive";
  if (series && family === "PlainTime") return;
  return {family,series,profile:"temporalOverflowRead",features:["Temporal"]};
}

// This realm is disposable. The independent first run has no hooks.
// Retain the actual Test262 proxy and both conversion helpers unchanged.
export function observeOverflowRead(row,script,ctx) {
  const {path} = row, {family,series} = overflowReadSite(path);
  const C = ctx.Temporal[family], plain = family === "PlainTime";
  const fields = family === "ZonedDateTime" ? ["disambiguation","offset","overflow"] : ["overflow"];
  const expected = fields.flatMap(k => ["get options."+k,
    "get options."+k+".toString","call options."+k+".toString"]);
  const lexical = name => new Script(name).runInContext(ctx,{timeout:1000});
  const A = lexical("Array.prototype"), H = lexical("TemporalHelpers");
  const errors = [lexical("TypeError"),lexical("RangeError")];
  const calls = [], caught = new Set(), removed = new Set();
  let log, proxy, result, comparisons = 0, clears = 0, labels;
  const trace = n => series && n !== 1 ? expected : [];
  H.propertyBagObserver = new Proxy(H.propertyBagObserver,{
    apply(fn,self,args) {
      assert.equal(plain,false,path);
      assert.equal(proxy,undefined,path);
      assert.equal(args[2],"options",path);
      log = args[0];
      assert.equal(Object.getPrototypeOf(log),A,path);
      assert.deepEqual([...log],[],path);
      proxy = Reflect.apply(fn,self,args);
      return proxy;
    },
  });
  C.from = new Proxy(C.from,{
    apply(fn,self,args) {
      const n = calls.length;
      assert.equal(self,C,path);
      assert.equal(n,clears,path);
      assert.equal(n,comparisons,path);
      assert.equal(args.length,2,path);
      if (plain) {
        proxy = args[1];
        assert.equal(typeof Object.getOwnPropertyDescriptor(proxy,"overflow").get,"function",path);
      }
      assert.equal(args[1],proxy,path);
      assert.equal(typeof args[0],["string","number","object"][n],path);
      calls.push(args[0]);
      let out;
      try {
        out = Reflect.apply(fn,self,args);
      } catch (err) {
        assert.ok(!series || n > 0,path);
        assert.equal(Object.getPrototypeOf(err),errors[series && n===1 ? 0 : 1].prototype,path);
        assert.ok(!caught.has(err),path);
        caught.add(err);
        throw err;
      }
      assert.ok(series && n===0,path);
      assert.equal(Object.getPrototypeOf(out),C.prototype,path);
      result = out;
      return out;
    },
  });
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,self,args) {
      if (plain) log = args[0];
      const n = comparisons++;
      assert.equal(n+1,calls.length,path);
      assert.equal(args[0],log,path);
      assert.notEqual(args[1],log,path);
      assert.deepEqual([...args[0]],trace(n),path);
      assert.deepEqual([...args[1]],trace(n),path);
      if (n===0) labels = args[1];
      if (n===1) assert.notEqual(args[1],labels,path);
      if (n===2) assert.equal(args[1],labels,path);
      return Reflect.apply(fn,self,args);
    },
  });
  A.splice = new Proxy(A.splice,{
    apply(fn,self,args) {
      if (self!==log) return Reflect.apply(fn,self,args);
      const n = clears++;
      assert.equal(comparisons,n+1,path);
      assert.deepEqual([...args],[0],path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(out),A,path);
      assert.notEqual(out,log,path);
      assert.ok(!removed.has(out),path);
      removed.add(out);
      assert.deepEqual([...out],trace(n),path);
      assert.deepEqual(Reflect.ownKeys(log),["length"],path);
      assert.equal(log.length,0,path);
      return out;
    },
  });
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.equal(calls.length,series ? 3 : 1,path);
  assert.equal(caught.size,series ? 2 : 1,path);
  assert.equal(comparisons,calls.length,path);
  assert.equal(clears,series ? 2 : 0,path);
  assert.equal(lexical("actual"),log,path);
  assert.equal(lexical(plain ? "object" : "options"),proxy,path);
  if (series) {
    assert.equal(lexical("result"),result,path);
    assert.equal(lexical("expected"),labels,path);
  }
}
