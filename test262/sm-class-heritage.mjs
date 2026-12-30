import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/staging/sm/class/classHeritage.js",{"sha256":"bf2774003166d5422f247a0bc1f1aa9dd8113feab28f122a4dda489d1b3c1cb7","kind":"both","probes":22,"profile":"smClassHeritage","dynamic":true}],
]);

const gate = pinned(cases, new Map([
  ["smClassHeritage", { flags: [], modes: ["sloppy", "strict"] }]
]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smClassHeritage") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

export const smClassHeritage = makeObserver(cases,(ctx,row,mode,spec,source) => {
  gate.requireSource(row,spec,source);
  const {path} = row;
  const O = ctx.Object.prototype, F = ctx.Function.prototype;
  const errors = [null,null,"nope","nopeExpr","stillNo","stillNoExpr"];
  const arrays = new Set(), results = new Set(), fresh = new Set();
  const types = [], arrows = new Set(), methods = new Set();
  let caught = 0, seen = 0, calls = 0, closed = 0;
  let base, basic, firstPrototype;
  const finishErrors = observeClassThrows(ctx,path,errors.map(() => ctx.TypeError),(f,i) => {
    assert.equal(i,caught++,path);
    assert.equal(f.length,0,path);
    if (i < 2) {
      assert.equal(seen,0,path);
      assert.equal(Object.hasOwn(f,"prototype"),false,path);
      arrows.add(f);
    } else {
      assert.equal(f,ctx[errors[i]],path);
      assert.equal(closed,2,path);
      assert.equal(seen,16,path);
      const d = Object.getOwnPropertyDescriptor(ctx.nope,"prototype");
      assert.ok(d.writable && !d.configurable && !d.enumerable,path);
      if (i === 2) firstPrototype = d.value;
      assert.equal(firstPrototype.constructor,ctx.nope,path);
      assert.equal(d.value,i < 4 ? firstPrototype : "not really, no",path);
    }
  });

  function watch(owner,name,extension,position,slot,previous,value,shared = false) {
    const d = Object.getOwnPropertyDescriptor(owner,name);
    assert.ok(d.configurable && d.writable && !d.enumerable,path);
    assert.equal(d.value.name,name,path);
    assert.equal(d.value.length,0,path);
    methods.add(d.value);
    const hook = new Proxy(d.value,{apply(fn,self,args) {
      try {
        assert.equal(position,calls++,path);
        assert.equal(seen,8 + 5 * Math.floor(position/3) + position%3,path);
        assert.equal(args.length,0,path);
        assert.equal(ctx[slot],previous,path);
        if (shared) assert.equal(self,extension,path);
        else {
          assert.equal(Object.getPrototypeOf(self),extension.prototype,path);
          assert.deepEqual(Reflect.ownKeys(self),[],path);
          assert.ok(!fresh.has(self),path);
          fresh.add(self);
        }
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
        assert.equal(ctx[slot],value,path);
        return result;
      } finally {
        Object.defineProperty(owner,name,d);
      }
    }});
    Object.defineProperty(owner,name,{...d,value:hook});
  }

  const proto = ctx.Array.prototype, symbol = Symbol.iterator;
  const values = proto[symbol], expected = [F,O,F,null,F,null];
  proto[symbol] = new Proxy(values,{apply(fn,self,args) {
    assert.equal(caught,2,path);
    const id = arrays.size;
    assert.equal(closed,id,path);
    assert.ok(id < 2 && !arrays.has(self),path);
    assert.equal(seen,id ? 6 : 2,path);
    assert.equal(Object.getPrototypeOf(self),proto,path);
    assert.equal(args.length,0,path);
    assert.equal(self.length,2,path);
    assert.equal(self[1],id ? ctx.derivedExpr : ctx.nullExtendsExpr,path);
    arrays.add(self);
    const it = Reflect.apply(fn,self,args);
    let step = 0;
    Object.defineProperty(it,"next",{value:new Proxy(it.next,{apply(next,receiver,argv) {
      assert.equal(receiver,it,path);
      assert.equal(argv.length,0,path);
      assert.ok(step <= 2,path);
      assert.equal(seen,id ? 6+5*step : 2+2*step,path);
      const out = Reflect.apply(next,receiver,argv);
      assert.equal(Object.getPrototypeOf(out),O,path);
      assert.ok(!results.has(out),path);
      results.add(out);
      assert.equal(out.done,step === 2,path);
      assert.equal(out.value,self[step],path);
      if (step === 2) {
        closed++;
      } else {
        const C = out.value;
        assert.equal(C.name,id ? (step ? "derivedExpr" : "derived") :
          (step ? "nullExtendsExpr" : "nullExtends"),path);
        assert.equal(C.prototype.constructor,C,path);
        types.push(C);
        if (!id) {
          assert.equal(Object.getPrototypeOf(C),F,path);
          assert.equal(Object.getPrototypeOf(C.prototype),null,path);
        } else {
          if (step === 0) base = Object.getPrototypeOf(C);
          assert.equal(Object.getPrototypeOf(C),base,path);
          assert.equal(Object.getPrototypeOf(C.prototype),base.prototype,path);
          assert.ok(!Object.hasOwn(C.prototype,"method") && !Object.hasOwn(C,"staticMethod"),path);
          assert.notEqual(C.prototype.override,base.prototype.override,path);
          expected.push(base,base.prototype,true,"derived",true);
          watch(base.prototype,"method",C,step*3,"baseMethodCalled",false,true);
          watch(C.prototype,"override",C,step*3+1,"overrideCalled","","derived");
          watch(base,"staticMethod",C,step*3+2,"staticMethodCalled",false,true,true);
        }
      }
      step++;
      return out;
    }})});
    return it;
  }});

  const original = ctx.assert.sameValue;
  ctx.assert.sameValue = new Proxy(original,{apply(fn,self,args) {
    assert.equal(caught,2,path);
    assert.equal(self,ctx.assert,path);
    assert.ok(seen < expected.length,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],expected[seen],path);
    assert.equal(args[1],expected[seen],path);
    if (seen >= 6) {
      const round = Math.floor((seen-6)/5), step = (seen-6)%5;
      assert.equal(calls,round*3+Math.max(step-1,0),path);
      if (step === 0) {
        assert.equal(ctx.baseMethodCalled,false,path);
        assert.equal(ctx.staticMethodCalled,false,path);
        assert.equal(ctx.overrideCalled,"",path);
      }
    }
    seen++;
    return Reflect.apply(fn,self,args);
  }});
  return output => {
    ctx.assert.sameValue = original;
    proto[symbol] = values;
    finishErrors();
    assert.equal(output,undefined,path);
    assert.equal(caught,6,path);
    assert.equal(arrows.size,2,path);
    assert.equal(seen,16,path);
    assert.equal(seen+caught,spec.probes,path);
    assert.equal(arrays.size,2,path);
    assert.equal(results.size,6,path);
    assert.equal(closed,2,path);
    assert.equal(calls,6,path);
    assert.equal(methods.size,4,path);
    assert.equal(fresh.size,4,path);
    basic = new Script("basic").runInContext(ctx,{timeout:1000});
    assert.equal(Object.getPrototypeOf(basic),F,path);
    assert.equal(Object.getPrototypeOf(basic.prototype),O,path);
    assert.equal(new Script("base").runInContext(ctx,{timeout:1000}),base,path);
    assert.equal(new Script("nullExtends").runInContext(ctx,{timeout:1000}),types[0],path);
    assert.equal(new Script("derived").runInContext(ctx,{timeout:1000}),types[2],path);
    assert.equal(new Set([basic,base,...types]).size,6,path);
  };
});
