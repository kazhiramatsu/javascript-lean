import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/methodName.js",{"sha256":"42aac3af8c7ecece8003f1f478e4e301ce8e2ee7befc6d2d3e323ef1660d6b1b","kind":"names","probes":12,"profile":"smClassMembers"}],
  ["test/staging/sm/class/methodsPrototype.js",{"sha256":"527423371c45d188477509423de2901cb9a7398f006020fadd193887afd0f028","kind":"prototypes","probes":9,"profile":"smClassMembers"}],
]);


const fields = [
  ["getter","get"],["setter","set"],["method","value"],
  ["staticGetter","get"],["staticSetter","set"],["staticMethod","value"],
  ["1","get"],["2","set"],["3","value"],
  ["4","get"],["5","set"],["6","value"]
];

const title = (k,kind) => kind === "value" ? k : kind + " " + k;

function method(owner,key,part,path) {
  const d = Object.getOwnPropertyDescriptor(owner,key);
  assert.equal(d.enumerable,false,path);
  assert.equal(d.configurable,true,path);
  if (part === "value") assert.equal(d.writable,true,path);
  const f = d[part];
  assert.equal(typeof f,"function",path);
  assert.equal(f.name,title(key,part),path);
  assert.equal(f.length,part === "set" ? 1 : 0,path);
  for (const k of ["length","name"]) {
    const slot = Object.getOwnPropertyDescriptor(f,k);
    assert.equal(slot.writable,false,path);
    assert.equal(slot.enumerable,false,path);
    assert.equal(slot.configurable,true,path);
  }
  return f;
}

function pulls(ctx,path,trace) {
  const ap = ctx.Array.prototype, iter = ctx.Symbol.iterator;
  const oop = ctx.Object.prototype;
  const proto = Object.getOwnPropertyDescriptor(oop,"__proto__");
  const originalOwn = oop.hasOwnProperty;
  const originalIter = ap[iter];
  const objects = new Set(), values = [], parents = [];
  let active, count = 0, opened = 0;
  Object.defineProperty(oop,"__proto__",{...proto,get:new Proxy(proto.get,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      assert.equal(self,ctx.test,path);
      const parent = Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(self),parent,path);
      parents.push(parent);
      trace.push("parent");
      return parent;
    }
  })});
  ap[iter] = new Proxy(originalIter,{apply(fn,self,args) {
    assert.equal(active,undefined,path);
    assert.equal(args.length,0,path);
    assert.equal(self,opened === 0 ? ctx.hasPrototype : ctx.hasNoPrototype,path);
    const stop = opened === 0 ? 3 : 6;
    assert.equal(self.length,stop,path);
    assert.equal(Object.getPrototypeOf(self),ap,path);
    opened++;
    let i = 0;
    active = Reflect.apply(fn,self,args);
    trace.push("start");
    Object.defineProperty(active,"next",{value:new Proxy(active.next,{apply(pull,receiver,argv) {
      assert.equal(receiver,active,path);
      assert.equal(argv.length,0,path);
      const result = Reflect.apply(pull,receiver,argv);
      assert.equal(Object.getPrototypeOf(result),oop,path);
      assert.equal(objects.has(result),false,path);
      objects.add(result);
      assert.equal(result.done,i === stop,path);
      assert.equal(result.value,i === stop ? undefined : self[i],path);
      if (i++ === stop) {
        active = undefined;
        trace.push("stop");
      } else {
        assert.equal(typeof result.value,"function",path);
        values.push(result.value);
        trace.push("next");
      }
      return result;
    }})});
    return active;
  }});
  oop.hasOwnProperty = new Proxy(originalOwn,{apply(fn,self,args) {
    assert.equal(args.length,1,path);
    assert.equal(args[0],"prototype",path);
    assert.equal(self,values[count],path);
    assert.equal(self,ctx.fun,path);
    const answer = Reflect.apply(fn,self,args);
    assert.equal(answer,count++ < 3,path);
    trace.push("own");
    return answer;
  }});
  return C => {
    Object.defineProperty(oop,"__proto__",proto);
    oop.hasOwnProperty = originalOwn;
    ap[iter] = originalIter;
    const p = C.prototype;
    assert.equal(Object.getPrototypeOf(ctx.test),p,path);
    assert.equal(active,undefined,path);
    assert.equal(opened,2,path);
    assert.equal(count,9,path);
    assert.equal(objects.size,11,path);
    assert.deepEqual(parents,[p,p],path);
    const expected = [
      C,method(p,"generator","value",path),method(C,"staticGenerator","value",path),
      ...fields.slice(0,6).map((_,i) => {
        const offset = [2,0,1,5,3,4][i];
        return method(offset < 3 ? p : C,...fields[offset],path);
      })
    ];
    assert.equal(new Set(values).size,9,path);
    for (let i = 0;i < expected.length;i++) {
      assert.equal(values[i],expected[i],path);
      assert.equal(Object.hasOwn(expected[i],"prototype"),i < 3,path);
    }
    assert.equal(ctx.fun,expected.at(-1),path);
  };
}

export const smClassMembers = makeObserver(cases,(ctx,{path},mode,spec) => {
  const names = spec.kind === "names";
  const op = ctx.Object, descriptor = op.getOwnPropertyDescriptor;
  const descriptors = [], trace = [], results = [];
  const end = names ? undefined : pulls(ctx,path,trace);
  op.getOwnPropertyDescriptor = new Proxy(descriptor,{apply(fn,self,args) {
    assert.equal(self,op,path);
    assert.equal(args.length,2,path);
    const d = Reflect.apply(fn,self,args);
    assert.equal(Object.getPrototypeOf(d),op.prototype,path);
    assert.deepEqual(Reflect.ownKeys(d),["get","set","enumerable","configurable"],path);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,true,path);
    descriptors.push([args[0],args[1],d]);
    trace.push("descriptor");
    return d;
  }});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    const i = results.length;
    assert.equal(args[0],names ? title(...fields[i]) : i < 3,path);
    assert.equal(args[1],args[0],path);
    const out = Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    results.push(args[0]);
    trace.push("same");
    return out;
  }});
  return result => {
    op.getOwnPropertyDescriptor = descriptor;
    const C = new Script("TestClass").runInContext(ctx,{timeout:1000});
    assert.equal(result,undefined,path);
    assert.equal(C.prototype.constructor,C,path);
    assert.equal(results.length,spec.probes,path);
    end?.(C);
    let index = 0;
    for (const [i,[k,part]] of fields.slice(0,names ? 12 : 6).entries()) {
      const owner = i % 6 < 3 ? C.prototype : C;
      const f = method(owner,k,part,path);
      if (names) assert.equal(f.name,results[i],path);
      if (part === "value") continue;
      const [o,key,d] = descriptors[index++];
      assert.equal(o,owner,path);
      assert.equal(key,k,path);
      assert.equal(f,d[part],path);
      assert.equal(d[part === "get" ? "set" : "get"],undefined,path);
    }
    assert.equal(index,descriptors.length,path);
    assert.equal(new Set(descriptors.map(x => x[2])).size,index,path);
    const loop = n => ["start",...Array(n).fill(["next","own","same"]).flat(),"stop"];
    assert.deepEqual(trace,names
      ? fields.flatMap(([,part]) => part === "value" ? ["same"] : ["descriptor","same"])
      : [...loop(3),"parent","descriptor","parent","descriptor","descriptor","descriptor",...loop(6)],path);
  };
});
