import assert from "node:assert/strict";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";
import { foreignGate } from "./sm-typed-foreign.mjs";
import { typedSlots } from "./sm-typed-set.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/constructor-ArrayBuffer-species-wrap.js",{"sha256":"1488ba65698815538bd61ba195ff0bca6c659e2569be23b91a6d83e1db7242d0","kind":"wrap","probes":600,"profile":"smTypedWrap","evals":221,"dynamic":true}],
]);

const gate = foreignGate(cases,"smTypedWrap");
export const verifyEval = gate.verifyEval;
const payload = [1,2,3,4,5];
const declarations = `
var origSpecies = Object.getOwnPropertyDescriptor(ArrayBuffer, Symbol.species);
var modSpecies = {
  get() {
    throw new Error("unexpected @@species access");
  }
};
`;

function watch(global,path,base,step) {
  const target = global.ArrayBuffer;
  const native = Object.getOwnPropertyDescriptor(target,Symbol.species);
  const read = () => Object.getOwnPropertyDescriptor(target,Symbol.species);
  assert.equal(Object.getPrototypeOf(native.get),global.Function.prototype,path);
  assert.equal(native.set,undefined,path);
  assert.equal(native.enumerable,false,path);
  assert.equal(native.configurable,true,path);
  assert.equal(Reflect.apply(native.get,target,[]),target,path);
  let original, modified, count = 0, errors = 0;
  const ErrorClass = global.Error;
  global.Error = new Proxy(ErrorClass,{
    construct(fn,args,nt) {
      errors++;
      return Reflect.construct(fn,args,nt);
    },
  });
  global.Object.getOwnPropertyDescriptor = new Proxy(global.Object.getOwnPropertyDescriptor,{
    apply(fn,self,args) {
      assert.equal(self,global.Object,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],target,path);
      assert.equal(args[1],Symbol.species,path);
      assert.equal(original,undefined,path);
      assert.equal(count,0,path);
      assert.equal(step(),base,path);
      original = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(original),global.Object.prototype,path);
      assert.deepEqual({...original},native,path);
      return original;
    },
  });
  global.Object.defineProperty = new Proxy(global.Object.defineProperty,{
    apply(fn,self,args) {
      assert.equal(self,global.Object,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],target,path);
      assert.equal(args[1],Symbol.species,path);
      assert.ok(original && count < 200,path);
      assert.equal(step(),base+2*Math.floor(count/2),path);
      const installing = count % 2 === 0;
      if (installing) {
        assert.deepEqual(read(),native,path);
        modified ??= args[2];
        assert.equal(Object.getPrototypeOf(modified),global.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(modified),["get"],path);
        assert.equal(Object.getPrototypeOf(modified.get),global.Function.prototype,path);
        assert.notEqual(modified.get,native.get,path);
      } else {
        assert.deepEqual(read(),{...native,get:modified.get},path);
      }
      assert.equal(args[2],installing ? modified : original,path);
      const output = Reflect.apply(fn,self,args);
      assert.equal(output,target,path);
      assert.deepEqual(read(),installing ? {...native,get:modified.get} : native,path);
      count++;
      return output;
    },
  });
  return {
    count: () => count,
    checkBindings() {
      for (const [key,val] of [["origSpecies",original],["modSpecies",modified]]) {
        const d = Object.getOwnPropertyDescriptor(global,key);
        assert.equal(d.value,val,path);
        assert.equal(d.configurable,true,path);
        assert.equal(d.writable,true,path);
        assert.equal(d.enumerable,true,path);
      }
    },
    finish() {
      assert.equal(count,200,path);
      assert.deepEqual(read(),native,path);
      assert.equal(errors,0,path);
      assert.throws(() => Reflect.apply(modified.get,target,[]),e =>
        Object.getPrototypeOf(e) === ErrorClass.prototype &&
        e.message === "unexpected @@species access",path);
      assert.equal(errors,1,path);
    },
  };
}

export const smTypedWrap = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row;
  const { native } = shell(ctx,path);
  const slots = [...native].map(c => typedSlots(ctx,path,c));
  const names = [...native].map(c => c.name);
  const ab = ctx.ArrayBuffer;
  const plan = Array.from({length:30},() => [...native].flatMap(c => [[c,c],[ab,ab]])).flat();
  assert.equal(plan.length,spec.probes,path);
  const finish = sameChecks(ctx,path,plan);
  const views = new Set(), buffers = new Set(), donors = new Set(), sources = new Set();
  let seen = 0, pending, foreign;
  const local = watch(ctx,path,200,() => seen);
  const realm = gate.install(ctx,row,spec,source,global => {
    foreign = watch(global,path,400,() => seen);
    const donor = i => ({
      text: "new " + names[i] + "([1, 2, 3, 4, 5]);",
      result(v) {
        assert.equal(Object.getPrototypeOf(v),global[names[i]].prototype,path);
        assert.deepEqual([...v],payload,path);
        const b = slots[i].original(v);
        assert.equal(Object.getPrototypeOf(b),global.ArrayBuffer.prototype,path);
        assert.ok(!donors.has(v) && !sources.has(b),path);
        donors.add(v);
        sources.add(b);
      }
    });
    return index => {
      if (index < 10) {
        assert.equal(seen,index*20,path);
        return donor(index);
      }
      if (index === 10) {
        assert.equal(seen,400,path);
        assert.equal(local.count(),200,path);
        assert.equal(global.otherArrayBuffer,ab,path);
        assert.notEqual(global.ArrayBuffer,ab,path);
        return { text:declarations, result(v) { assert.equal(v,undefined,path); } };
      }
      const i = Math.floor((index-11)/21), j = (index-11)%21;
      const before = 20*i+Math.max(0,j-1);
      assert.equal(seen,400+before-before%2,path);
      assert.equal(foreign.count(),before,path);
      if (!j) return donor(i);
      const name = j%2 === 1 ? "modSpecies" : "origSpecies";
      return {
        text: "Object.defineProperty(ArrayBuffer, Symbol.species, "+name+");",
        result(v) {
          assert.equal(v,global.ArrayBuffer,path);
          assert.equal(foreign.count(),before+1,path);
          foreign.checkBindings();
        }
      };
    };
  });
  ctx.Object.getPrototypeOf = new Proxy(ctx.Object.getPrototypeOf,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      assert.ok(seen < spec.probes,path);
      const i = Math.floor(seen/2)%10;
      const [item] = args;
      const result = Reflect.apply(fn,self,args);
      const complete = seen-seen%2+2;
      assert.equal(local.count(),Math.max(0,Math.min(200,complete-200)),path);
      assert.equal(foreign.count(),Math.max(0,complete-400),path);
      if (seen % 2 === 0) {
        assert.ok(!views.has(item) && !donors.has(item),path);
        views.add(item);
        pending = slots[i].original(item);
        slots[i].state(item,pending,5,false);
        assert.deepEqual([...item],payload,path);
        assert.equal(result,native[i].prototype,path);
      } else {
        assert.equal(item,pending,path);
        assert.ok(!buffers.has(item) && !sources.has(item),path);
        buffers.add(item);
        assert.equal(result,ab.prototype,path);
      }
      seen++;
      return result;
    },
  });
  return output => {
    assert.equal(output,undefined,path);
    const peer = realm();
    assert.equal(peer.otherArrayBuffer,ab,path);
    assert.equal(seen,spec.probes,path);
    assert.equal(views.size,300,path);
    assert.equal(buffers.size,300,path);
    assert.equal(donors.size,20,path);
    assert.equal(sources.size,20,path);
    finish();
    local.finish();
    foreign.finish();
  };
});
