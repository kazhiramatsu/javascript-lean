import assert from "node:assert/strict";
import { factoryHost } from "./realm.mjs";
import { pinned, scripts } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const profile = "argumentIteratorFrames";
const path = "test/staging/sm/Function/arguments-iterator.js";
const site = Object.freeze({
  profile,sha256:"61a00e4e6fc00d1db8209f7306251a730c68ca18dbf98889674e1c7b35b9bc1e"
});
const cases = new Map([[path,site]]);
const gate = pinned(cases,new Map([[profile,{
  flags:["noStrict"],modes:["sloppy"],includes:["deepEqual.js"]
}]]),new Map([...scripts,
  ["deepEqual.js","b884b27b927d91c62eb9fc7d2ff9d76050d524d8179b9993eda3d5a2d9f86525"]
]));

export function preflight(row,name,harness) {
  if (name !== profile) return false;
  assert.deepEqual(row.features,[],row.path);
  assert.equal(gate.verifyEval(row,name,harness),false,row.path);
  return true;
}

// Only these two exact substitution-free indirect evaluations are allowed.
const texts = [
  "\nfunction f(a, b, c) {\n  return arguments[Symbol.iterator].name;\n}\nf(1, 2, 3);\n",
  "\nfunction f([a], b, c) {\n  return arguments[Symbol.iterator].name;\n}\nf([1], 2, 3);\n"
];

function install(ctx,row,mode,spec,source) {
  gate.requireSource(row,spec,source);
  assert.equal(mode,"sloppy",path);
  const template = /g([12])\.eval\(`([^`]+)`\)/g;
  assert.deepEqual(Array.from(source.matchAll(template),m => [m[1],m[2]]),
    [["1",texts[0]],["2",texts[1]]],path);
  const original = ctx.Array.prototype.values;
  assert.equal(original,ctx.Array.prototype[Symbol.iterator],path);
  const intrinsics = new Set([original]);
  const peers = [];
  let evaluated = 0, simple = 0, deep = 0;
  const created = factoryHost(ctx,2,peer => {
    const i = peers.length;
    assert.equal(i,evaluated,path);
    assert.equal(simple,i*13+12,path);
    assert.equal(deep,(i+1)*9,path);
    const values = peer.Array.prototype.values;
    assert.ok(!intrinsics.has(values),path);
    assert.equal(values,peer.Array.prototype[Symbol.iterator],path);
    assert.equal(Object.getPrototypeOf(values),peer.Function.prototype,path);
    intrinsics.add(values);
    peers.push(peer);
    const evaluate = Object.getOwnPropertyDescriptor(peer,"eval");
    assert.equal(typeof evaluate.value,"function",path);
    assert.notEqual(evaluate.value,ctx.eval,path);
    Object.defineProperty(peer,"eval",{...evaluate,value:new Proxy(evaluate.value,{
      apply(fn,receiver,args) {
        assert.equal(receiver,peer,path);
        assert.equal(evaluated,i,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],texts[i],path);
        evaluated++;
        const value = Reflect.apply(fn,receiver,args);
        assert.equal(value,"values",path);
        assert.equal(Object.getPrototypeOf(peer.f),peer.Function.prototype,path);
        assert.equal(peer.Array.prototype.values,values,path);
        return value;
      }
    })});
  });

  const flat = [true,false,false,false,false,original,"values",true,original,true,false,true,"values"];
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(args.length,2,path);
      assert.ok(simple < 26,path);
      const pos = simple % 13;
      const side = Math.floor(simple / 13);
      assert.equal(evaluated,side + Number(pos === 12),path);
      assert.equal(deep,(side + Number(pos === 12))*9,path);
      assert.equal(args[0],flat[pos],path);
      assert.equal(args[1],flat[pos],path);
      simple++;
      return Reflect.apply(fn,receiver,args);
    }
  });
  const issued = new Set();
  function checkValue(value,expected) {
    if (!Array.isArray(expected)) return assert.equal(value,expected,path);
    assert.ok(Array.isArray(value),path);
    assert.equal(Object.getPrototypeOf(value),ctx.Array.prototype,path);
    assert.equal(value.length,expected.length,path);
    for (let i=0;i<expected.length;i++) {
      assert.ok(Object.hasOwn(value,i),path);
      checkValue(value[i],expected[i]);
    }
  }

  ctx.assert.deepEqual = new Proxy(ctx.assert.deepEqual,{
    apply(fn,receiver,args) {
      assert.equal(args.length,2,path);
      assert.ok(deep < 18,path);
      const side = Math.floor(deep / 9);
      assert.equal(evaluated,side,path);
      assert.equal(simple,side*13+12,path);
      const pos = deep % 9;
      const base = [side ? [10] : 10,20,30];
      const arrays = [base,[base[0],side ? 20 : 40,30],[...base,undefined],base,[40,50,60]];
      for (const value of args) {
        assert.ok(!issued.has(value),path);
        issued.add(value);
        if (pos >= 4) checkValue(value,arrays[pos-4]);
        else {
          assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(value),["value","done"],path);
          for (const key of ["value","done"]) {
            const d = Object.getOwnPropertyDescriptor(value,key);
            assert.ok(Object.hasOwn(d,"value") && d.configurable && d.enumerable && d.writable,path);
          }
          checkValue(value.value,base[pos]);
          assert.equal(value.done,pos === 3,path);
        }
      }
      deep++;
      return Reflect.apply(fn,receiver,args);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    created();
    assert.equal(peers.length,2,path);
    assert.equal(ctx.g1,peers[0],path);
    assert.equal(ctx.g2,peers[1],path);
    assert.equal(simple,26,path);
    assert.equal(deep,18,path);
    assert.equal(evaluated,2,path);
    assert.equal(issued.size,36,path);
  };
}

export const argumentIteratorFrames = makeObserver(cases,install);
