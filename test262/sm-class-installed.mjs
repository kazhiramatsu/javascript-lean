import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/methodInstallation.js",{"sha256":"4e3693d61a28de8f1c202618938cecebe2452eb9195a41d7e16494c1e7209f9c","kind":"installed","probes":70,"profile":"smClassInstalled"}],
]);

const labels = ["constructor","__proto__","getter","setter","staticMethod","staticGetter","staticSetter"];
const flags = ["constructorCalled","methodCalled","getterCalled","setterCalled","staticMethodCalled","staticGetterCalled","staticSetterCalled"];
const descVars = ["aConstDesc","aMethDesc","aGetDesc","aSetDesc","aStaticMethDesc","aStaticGetDesc","aStaticSetDesc"];

function trace(root) {
  const events = [];
  const same = (value,global) => events.push(["same",value,global]);
  for (let round=0;round<2;round++) {
    for (let i=0;i<7;i++) {
      if (i===1) same(root);
      if (i>=4) {
        events.push(["absent",i]);
        same(undefined);
      }
      events.push(["own",i]);
      if (i<2) same(true);
      same(true);
      same(false);
      if (i===4) same(true);
      if (i>=2) events.push(["refuse",i]);
      same(true,flags[i]);
      if (i===3) events.push(["again",i],["deep"]);
    }
    events.push(["next",0],["next",1],["next",2],["join"]);
    same("cow,pig");
  }
  return events;
}

export const smClassInstalled = makeObserver(cases,(ctx,{path},mode,spec) => {
  const {Object:O, Array:A} = ctx;
  const descriptors = new Set(), instances = new Set(), classes = [], results = new Set();
  const plan = trace(O.prototype);
  let n = 0, count = 0, C, setter, copy, iterator;
  const consume = (op) => {
    assert.ok(n<plan.length,path);
    const [name,...args] = plan[n++];
    assert.equal(op,name,path);
    return args;
  };
  const caught = observeClassThrows(ctx,path,Array(10).fill(ctx.TypeError),() => {
    const [i] = consume("refuse");
    assert.equal(ctx[flags[i]],true,path);
    const d = ctx[descVars[i]];
    assert.ok(descriptors.has(d),path);
    const m = d.value ?? d.get ?? d.set;
    assert.equal(Object.hasOwn(m,"prototype"),false,path);
    count++;
  });

  const g = new Script("Object.getPrototypeOf((function*(){}).prototype)")
    .runInContext(ctx,{timeout:1000});
  const oldNext = g.next;
  g.next = new Proxy(oldNext,{apply(f,self,args) {
    const [i] = consume("next");
    assert.equal(args.length,0,path);
    if (!i) iterator = self;
    assert.equal(self,iterator,path);
    const method = C.prototype[Symbol.iterator];
    assert.equal(Object.getPrototypeOf(self),method.prototype,path);
    assert.equal(Object.getPrototypeOf(method.prototype),g,path);
    assert.equal(method.name,"[Symbol.iterator]",path);
    const r = Reflect.apply(f,self,args);
    assert.equal(Object.getPrototypeOf(r),O.prototype,path);
    assert.equal(results.has(r),false,path);
    results.add(r);
    assert.equal(r.value,["cow","pig",undefined][i],path);
    assert.equal(r.done,i===2,path);
    return r;
  }});
  const join = A.prototype.join;
  A.prototype.join = new Proxy(join,{apply(f,self,args) {
    if (plan[n]?.[0]!=="join") return Reflect.apply(f,self,args);
    consume("join");
    assert.equal(args.length,0,path);
    assert.equal(Object.getPrototypeOf(self),A.prototype,path);
    assert.equal(self.length,2,path);
    assert.equal(self[0],"cow",path);
    assert.equal(self[1],"pig",path);
    const text = Reflect.apply(f,self,args);
    assert.equal(text,"cow,pig",path);
    return text;
  }});

  const original = O.getOwnPropertyDescriptor;
  O.getOwnPropertyDescriptor = new Proxy(original,{apply(f,self,args) {
    assert.equal(self,O,path);
    assert.equal(args.length,2,path);
    const op = plan[n]?.[0];
    assert.ok(op==="own" || op==="absent" || op==="again",path);
    const [i] = consume(op);
    const [owner,k] = args;
    assert.equal(k,labels[i],path);
    const d = Reflect.apply(f,self,args);
    if (op==="absent") {
      assert.equal(d,undefined,path);
      assert.equal(Object.getPrototypeOf(owner),C.prototype,path);
      assert.ok(!instances.has(owner),path);
      instances.add(owner);
      return d;
    }
    if (!i) {
      C = d.value;
      assert.equal(C.name,classes.length ? "" : "testClass",path);
      assert.equal(Object.getPrototypeOf(C),ctx.Function.prototype,path);
      classes.push(C);
      for (const k of flags) assert.equal(ctx[k],false,path);
    }
    assert.equal(owner,i>=4 ? C : C.prototype,path);
    assert.equal(Object.getPrototypeOf(C.prototype),O.prototype,path);
    assert.equal(Object.getPrototypeOf(d),O.prototype,path);
    assert.ok(!descriptors.has(d),path);
    descriptors.add(d);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,true,path);
    if (i<2 || i===4) {
      assert.equal(d.writable,true,path);
      assert.equal(typeof d.value,"function",path);
    } else {
      const which = i===2 || i===5 ? "get" : "set";
      assert.equal(d[which].name,which+" "+k,path);
      assert.equal(d[which].length,which==="get" ? 0 : 1,path);
      assert.equal(d[which==="get" ? "set" : "get"],undefined,path);
    }
    if (i===3 && op==="own") setter = d;
    if (op==="again") copy = d;
    return d;
  }});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(f,self,args) {
    assert.equal(self,ctx.assert,path);
    const [value,global] = consume("same");
    assert.equal(args.length,2,path);
    assert.equal(args[0],value,path);
    assert.equal(args[1],value,path);
    if (global) assert.equal(ctx[global],true,path);
    count++;
    return Reflect.apply(f,self,args);
  }});
  ctx.assert.deepEqual = new Proxy(ctx.assert.deepEqual,{apply(f,self,args) {
    consume("deep");
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],setter,path);
    assert.equal(args[1],copy,path);
    assert.notEqual(setter,copy,path);
    assert.equal(setter.set,copy.set,path);
    assert.equal(setter.get,undefined,path);
    for (const d of args) assert.deepEqual(Object.keys(d),["get","set","enumerable","configurable"],path);
    count++;
    return Reflect.apply(f,self,args);
  }});
  return output => {
    O.getOwnPropertyDescriptor = original;
    A.prototype.join = join;
    g.next = oldNext;
    caught();
    assert.equal(output,undefined,path);
    assert.equal(count,spec.probes,path);
    assert.equal(n,plan.length,path);
    assert.equal(descriptors.size,16,path);
    assert.equal(instances.size,6,path);
    assert.equal(results.size,6,path);
    assert.equal(classes.length,2,path);
    assert.notEqual(classes[0],classes[1],path);
    assert.equal(new Script("testClass").runInContext(ctx,{timeout:1000}),classes[0],path);
    for (const k of flags) assert.equal(ctx[k],true,path);
  };
});
