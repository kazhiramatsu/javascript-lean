import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropHomeObject.js",{"sha256":"90794f6e23a912e2e3c69f890ca75d1e6b821d865fa332baa82554f2d9ef8288","kind":"both","probes":7,"profile":"smSuperHome"}],
]);

function pair(ctx,path,x) {
  assert.equal(Object.getPrototypeOf(x),ctx.Array.prototype,path);
  assert.equal(x.length,2,path);
  assert.equal(x[0],"llama",path);
  assert.equal(x[1],"alpaca",path);
}

export const smSuperHome = makeObserver(cases,(ctx,{path},mode,spec) => {
  const events = [], calls = [], pushed = [], seen = [];
  let source, log, want;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    calls.push(args[0]);
    events.push("same");
    const r = Reflect.apply(fn,self,args);
    assert.equal(r,undefined,path);
    return r;
  }});
  const arrays = ctx.Array.prototype;
  arrays[Symbol.iterator] = new Proxy(arrays[Symbol.iterator],{apply(fn,receiver,args) {
    assert.equal(source,undefined,path);
    assert.equal(Object.getPrototypeOf(receiver),arrays,path);
    assert.equal(receiver.length,2,path);
    assert.equal(args.length,0,path);
    source = receiver;
    events.push("open");
    const it = Reflect.apply(fn,receiver,args);
    it.next = new Proxy(it.next,{apply(next,self,params) {
      assert.equal(self,it,path);
      assert.equal(params.length,0,path);
      const res = Reflect.apply(next,self,params);
      assert.equal(res.done,seen.length === 2,path);
      assert.equal(res.value,seen.length === 2 ? undefined : source[seen.length],path);
      events.push(res.done ? "done" : "next");
      seen.push(res);
      return res;
    }});
    return it;
  }});
  arrays.push = new Proxy(arrays.push,{apply(fn,self,args) {
    assert.equal(args.length,1,path);
    assert.equal(self.length,pushed.length,path);
    assert.equal(args[0],pushed.length === 0 ? "llama" : "alpaca",path);
    const n = Reflect.apply(fn,self,args);
    pushed.push(self);
    assert.equal(n,pushed.length,path);
    events.push("push");
    return n;
  }});
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    log = args[0];
    want = args[1];
    assert.notEqual(log,want,path);
    pair(ctx,path,log);
    pair(ctx,path,want);
    const r = Reflect.apply(fn,self,args);
    assert.equal(r,undefined,path);
    events.push("check");
    return r;
  }});
  return value => {
    assert.equal(value,undefined,path);
    assert.equal(calls.length,spec.probes,path);
    assert.deepEqual(events,[...Array(spec.probes).fill("same"),"open","next","push",
      "next","push","done","check"],path);
    const get = k => new Script(k).runInContext(ctx,{timeout:1000});
    const d = get("derivedInstance"), proto = get("derived").prototype;
    assert.equal(Object.getPrototypeOf(d),proto,path);
    assert.equal(Object.getPrototypeOf(proto),get("base").prototype,path);
    assert.equal(Object.getPrototypeOf(get("derived")),get("base"),path);
    const obj = get("obj"), another = get("anotherObject");
    assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
    assert.equal(Object.getPrototypeOf(another),ctx.Object.prototype,path);
    assert.equal(new Set([obj,d,another]).size,3,path);
    assert.equal(obj.test,proto.test,path);
    assert.equal(get("testSolo"),proto.test,path);
    assert.equal(Object.hasOwn(get("arrowTest"),"prototype"),false,path);
    const str = get("strThis");
    assert.equal(str,"this is not an object!",path);
    const expected = [d,d,obj,undefined,another,str,d];
    for (let i = 0; i < calls.length; i++) assert.equal(calls[i],expected[i],path);
    assert.equal(source[0],get("base1"),path);
    assert.equal(source[1],get("base2"),path);
    assert.notEqual(source[0],source[1],path);
    assert.equal(new Set(seen).size,3,path);
    assert.equal(log,get("animals"),path);
    assert.equal(log,pushed[0],path);
    assert.equal(log,pushed[1],path);
  };
});
