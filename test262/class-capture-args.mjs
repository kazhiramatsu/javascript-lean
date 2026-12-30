import assert from "node:assert/strict";
import { Script } from "node:vm";
import { instrument, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/class/static-init-arguments-functions.js",{"sha256":"e3f3a1828e61a0dae4853603eee327a76e2441f38db3522c835fd37d624b806f","kind":"functions","probes":6,"profile":"classCaptureArgs"}],
  ["test/language/statements/class/static-init-arguments-methods.js",{"sha256":"be40d08cf79c929e2aec1d5af64ef007dc5ade064062bb14ed2d0cfab2116e73","kind":"methods","probes":9,"profile":"classCaptureArgs"}],
]);

const tables = {
  functions: [["fn","function"],["gen","generator function"],["asyncFn","async function"]],
  methods: [["method","method"],["getter",null],["setter","setter"],
            ["genMethod","generator method"],["asyncMethod","async method"]]
};
const descriptor = Object.getOwnPropertyDescriptor;
const prototype = Object.getPrototypeOf;

function payload(ctx,path,expected,obj) {
  assert.equal(prototype(obj),ctx.Object.prototype,path);
  assert.equal(Array.isArray(obj),false,path);
  assert.equal(Object.prototype.toString.call(obj),"[object Arguments]",path);
  const n = expected === null ? 0 : 1;
  assert.deepEqual(descriptor(obj,"length"),{value:n,writable:true,enumerable:false,configurable:true},path);
  if (n) {
    assert.deepEqual(descriptor(obj,"0"),{value:expected,writable:true,enumerable:true,configurable:true},path);
  }
  assert.equal(Object.hasOwn(obj,n),false,path);
  const d = descriptor(obj,"callee");
  assert.equal(d.configurable,false,path);
  assert.equal(d.enumerable,false,path);
  assert.equal(typeof d.get,"function",path);
  assert.equal(typeof d.set,"function",path);
  assert.equal(Object.hasOwn(obj,"caller"),false,path);
}

// An extra realm witnesses global writes in evaluation order. Access to
// the GeneratorPrototype intrinsic happens in that same realm. The first
// next must observe a captured parameter and no assignment from the body.
function activity(ctx,spec,path) {
  const jobs = tables[spec.kind];
  const generator = spec.kind === "methods" ? "genMethod" : "gen";
  const events = [];
  const values = new Map();
  const expected = [];
  if (spec.kind === "methods") expected.push("instance");
  for (const [dest,v] of jobs) {
    if (v !== null) expected.push(dest+"Param");
    if (dest===generator) expected.push("next");
    expected.push(dest);
  }
  for (const name of expected) {
    if (name==="next") continue;
    Object.defineProperty(ctx,name,{
      configurable:true,enumerable:true,
      get() {return values.get(name);},
      set(x) {
        assert.equal(values.has(name),false,path);
        events.push(name);
        values.set(name,x);
      }
    });
  }
  const proto = new Script("Object.getPrototypeOf((function* (){}).prototype)")
    .runInContext(ctx,{timeout:1000});
  const original = proto.next;
  proto.next = new Proxy(original,{
    apply(fn,receiver,args) {
      assert.equal(args.length,0,path);
      assert.equal(values.has(generator+"Param"),true,path);
      assert.equal(values.has(generator),false,path);
      events.push("next");
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(values.has(generator),true,path);
      assert.equal(values.get(generator),values.get(generator+"Param"),path);
      assert.equal(result.done,true,path);
      assert.equal(result.value,undefined,path);
      return result;
    }
  });
  let checks = 0;
  const harness = new Script("assert").runInContext(ctx,{timeout:1000});
  harness.compareArray = (xs,ys) => {
    assert.deepEqual(events,expected,path);
    assert.equal(xs.length,ys.length,path);
    for (let i=0;i<xs.length;i++) assert.equal(xs[i],ys[i],path);
    checks++;
  };
  return result => {
    proto.next = original;
    assert.equal(result,undefined,path);
    assert.deepEqual(events,expected,path);
    assert.equal(checks,spec.probes,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path}=row;
  const jobs=tables[spec.kind];
  const checks=[];
  for (const [name,value] of jobs) {
    checks.push([name,value,"body"]);
    if (value !== null) checks.push([name+"Param",value,"parameter"]);
  }
  assert.equal(checks.length,spec.probes,path);
  let seen=0;
  const arrays=new Set();
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,receiver,args) {
      assert.ok(seen<checks.length,path);
      const [name,value,label]=checks[seen++];
      assert.equal(args.length,3,path);
      const [xs,actual,message]=args;
      assert.equal(message,label,path);
      assert.equal(actual,ctx[name],path);
      assert.equal(prototype(xs),ctx.Array.prototype,path);
      assert.equal(Array.isArray(xs),true,path);
      arrays.add(xs);
      payload(ctx,path,value,actual);
      assert.equal(xs.length,actual.length,path);
      if (xs.length) assert.equal(xs[0],value,path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(arrays.size,spec.probes,path);
    assert.equal(seen,spec.probes,path);
    const identities=new Set();
    for (const [name,value] of jobs) {
      identities.add(ctx[name]);
      if (value !== null) assert.equal(ctx[name],ctx[name+"Param"],path);
    }
    assert.equal(identities.size,jobs.length,path);
    assert.equal(Object.hasOwn(ctx,"arguments"),false,path);
    assert.equal(Object.hasOwn(ctx,"test262"),false,path);
    if (spec.kind === "methods") {
      const p=prototype(ctx.instance);
      assert.equal(Object.hasOwn(ctx.instance,"accessor"),false,path);
      const d=descriptor(p,"accessor");
      assert.equal(typeof d.get,"function",path);
      assert.equal(typeof d.set,"function",path);
      assert.equal(d.enumerable,false,path);
      assert.equal(d.configurable,true,path);
      for (const name of ["method","gen","async"]) {
        assert.equal(typeof descriptor(p,name).value,"function",path);
      }
    }
    instrument(row,mode,spec,source,other=>activity(other,spec,path));
  };
}

export const classCaptureArgs = makeObserver(cases,monitor);
