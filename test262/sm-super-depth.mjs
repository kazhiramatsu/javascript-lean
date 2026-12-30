import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropChains.js",{"sha256":"4ae4d22ae5c48c483c266b1a0ac5ee40a854446fdedc17bcc3e8b01b6a06a6a0","kind":"chains","probes":6,"profile":"smSuperDepth","rounds":100}],
]);


export const smSuperDepth = makeObserver(cases,(ctx,{path},mode,spec) => {
  const read = name => new Script(name).runInContext(ctx,{timeout:1000});
  const get = Object.getPrototypeOf;
  const data = (o,k,v,w,e,c) => {
    const d = Object.getOwnPropertyDescriptor(o,k);
    assert.ok(d,path);
    assert.equal(d.value,v,path);
    assert.equal(d.writable,w,path);
    assert.equal(d.enumerable,e,path);
    assert.equal(d.configurable,c,path);
  };
  const original = ctx.assert.sameValue;
  const expected = [true,true,true,true,true,"yeehaw"];
  let n = 0, spare;
  ctx.assert.sameValue = new Proxy(original,{apply(fn,receiver,args) {
    assert.equal(receiver,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.ok(n < expected.length,path);
    for (const a of args) assert.equal(a,expected[n],path);
    const base = read("base"), middle = read("middle"), boot = ctx.bootlegMiddle;
    assert.equal(get(middle),base,path);
    assert.equal(get(middle.prototype),base.prototype,path);
    assert.equal(get(boot),ctx.Function.prototype,path);
    if (!n) spare = boot.prototype;
    if (n < 2) {
      assert.notEqual(spare,middle.prototype,path);
      data(boot,"prototype",spare,true,false,false);
    } else data(boot,"prototype",middle.prototype,true,false,false);
    assert.equal(spare.constructor,boot,path);
    assert.equal(middle.prototype.constructor,middle,path);
    assert.equal(Object.hasOwn(base.prototype,"x"),n >= 4,path);
    const got = Reflect.apply(fn,receiver,args);
    assert.equal(got,undefined,path);
    n++;
    return got;
  }});
  return result => {
    ctx.assert.sameValue = original;
    assert.equal(n,spec.probes,path);
    assert.equal(result,undefined,path);
    assert.equal(read("CHAIN_LENGTH"),spec.rounds,path);
    const base = read("base"), middle = read("middle"), derived = read("derived");
    assert.equal(get(derived),middle,path);
    assert.equal(get(derived.prototype),middle.prototype,path);
    const instance = read("inst");
    assert.deepEqual(Reflect.ownKeys(instance),["baseCalled"],path);
    data(instance,"baseCalled",true,true,true,true);
    let ctor = read("chain"), proto = get(instance);
    const seen = new Set();
    for (let i = 0; i <= spec.rounds; i++) {
      assert.equal(ctor.name,"chain",path);
      assert.equal(ctor.length,0,path);
      assert.equal(typeof ctor,"function",path);
      assert.ok(!seen.has(ctor) && !seen.has(proto),path);
      seen.add(ctor);
      seen.add(proto);
      data(ctor,"prototype",proto,false,false,false);
      data(proto,"constructor",ctor,true,false,true);
      assert.deepEqual(Reflect.ownKeys(proto),["constructor"],path);
      ctor = get(ctor);
      proto = get(proto);
    }
    assert.equal(seen.size,2*(1+spec.rounds),path);
    assert.equal(ctor,base,path);
    assert.equal(proto,base.prototype,path);
    assert.equal(get(proto),ctx.Object.prototype,path);
    assert.equal(instance.testChain,proto.testChain,path);
    assert.equal(typeof proto.testChain,"function",path);
    data(proto,"x",expected.at(-1),true,true,true);
    assert.equal(instance.x,expected.at(-1),path);
  };
});
