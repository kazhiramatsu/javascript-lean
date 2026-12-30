import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/Promise/methods-non-enumerable.js",{"sha256":"355df7eda3b89c1b8a9300139bef693fa8aa05cc9484aa8233c350bbe430abfd","kind":"keys","probes":2,"profile":"smPromiseMeta"}],
  ["test/staging/sm/Promise/promise-species.js",{"sha256":"7050154bea6ad095255bb3a530dc6512173f2ffb47f35e70f3c8b2b5796f69b2","kind":"species","probes":5,"profile":"smPromiseMeta"}],
]);

export const smPromiseMeta = makeObserver(cases,(ctx,row,mode,spec) => {
  const { path } = row;
  const C = ctx.Promise, P = C.prototype, species = ctx.Symbol.species, O = ctx.Object;
  const isKeys = spec.kind === "keys";
  const values = isKeys ? [0,0] : [C,true,"function",true,undefined];
  assert.equal(values.length,spec.probes,path);
  const check = sameChecks(ctx,path,values.map(v => [v,v]));
  const seen = [];
  const target = isKeys ? "keys" : "getOwnPropertyDescriptor";
  const original = O[target];
  const before = Object.getOwnPropertyDescriptor(C,species);
  assert.equal(typeof before.get,"function",path);
  assert.equal(before.set,undefined,path);
  assert.equal(before.enumerable,false,path);
  assert.equal(before.configurable,true,path);
  O[target] = new Proxy(original,{
    apply(fn,receiver,args) {
      assert.equal(receiver,O,path);
      const actual = Reflect.apply(fn,receiver,args);
      if (isKeys) {
        assert.equal(args.length,1,path);
        assert.equal(args[0],[C,P][seen.length],path);
        assert.ok(Array.isArray(actual),path);
        assert.equal(Object.getPrototypeOf(actual),ctx.Array.prototype,path);
        assert.equal(actual.length,0,path);
        assert.equal(seen.includes(actual),false,path);
      } else {
        assert.equal(args.length,2,path);
        assert.equal(args[0],C,path);
        assert.equal(args[1],species,path);
        assert.equal(Object.getPrototypeOf(actual),O.prototype,path);
        assert.deepEqual(Reflect.ownKeys(actual),["get","set","enumerable","configurable"],path);
        for (const k of Reflect.ownKeys(actual)) {
          const d = Object.getOwnPropertyDescriptor(actual,k);
          assert.equal(d.value,before[k],path);
          assert.ok(d.writable && d.enumerable && d.configurable,path);
        }
      }
      seen.push(actual);
      return actual;
    },
  });
  return result => {
    O[target] = original;
    check();
    assert.equal(seen.length,isKeys ? 2 : 1,path);
    assert.equal(result,undefined,path);
    assert.equal(ctx.Promise,C,path);
    assert.equal(C.prototype,P,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(C,species),before,path);
  };
});
