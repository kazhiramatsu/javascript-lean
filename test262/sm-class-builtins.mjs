import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/staging/sm/class/extendBuiltinConstructors.js",{"sha256":"e040af26c0855a9afbb192ecf986714330644227a7d94c02e8d2c9abe9836664","kind":"both","probes":1710,"profile":"smClassBuiltins","dynamic":true,"unshared":1685}],
]);

const gate = pinned(cases, new Map([
  ["smClassBuiltins", { flags: [], modes: ["sloppy", "strict"] }]
]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smClassBuiltins") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

const columns = [
  "Int8Array","Uint8Array","Uint8ClampedArray","Int16Array","Uint16Array",
  "Int32Array","Uint32Array","Float32Array","Float64Array"
];

function schedule(shared) {
  const jobs = [];
  const push = (name,args = [],source) => jobs.push({name,args,source});
  for (const name of [
    "Function","Object","Boolean","Error","EvalError","RangeError","ReferenceError",
    "SyntaxError","TypeError","URIError","Number","Date"
  ]) push(name);
  push("Date",[5]);
  push("Date",[5,10]);
  push("RegExp");
  push("RegExp",[null],"literal");
  push("RegExp",["String Argument"]);
  for (const name of ["Map","Set","WeakMap","WeakSet","ArrayBuffer"]) push(name);
  const begin = jobs.length;
  for (const name of columns) {
    push(name);
    push(name,[5]);
    push(name,[null],"view");
    push(name,[null],"buffer");
  }
  push("DataView",[null],"buffer");
  push("DataView",[null],"foreign");
  push("String");
  push("Array");
  push("Array",[15]);
  push("Array",[3]);
  push("Array",["non-length one-arg"]);
  push("Array",[5,10,15,"these are elements"]);
  push("Promise",[null],"executor");
  if (shared) push("SharedArrayBuffer");
  return {jobs,begin};
}

export const smClassBuiltins = makeObserver(cases,(ctx,row,mode,spec,source) => {
  gate.requireSource(row,spec,source);
  const {path} = row;
  const shared = typeof ctx.SharedArrayBuffer === "function";
  const {jobs,begin} = schedule(shared);
  const equal = (x,y) => assert.equal(x,y,path);
  const proto = Object.getPrototypeOf;
  const A = ctx.Array.prototype, O = ctx.Object.prototype;
  const iter = ctx.Symbol.iterator, defaultValues = A[iter], check = ctx.assert.sameValue;
  const originals = new Map(), wrapped = new Map();
  const newTargets = new Set(), protos = new Set(), born = new Set();
  const arrays = new Set(), iterators = new Set(), pulls = new Set(), seeds = new Set();
  const own = (x,k) => Object.getOwnPropertyDescriptor(x,k);
  let index = 0, made = 0, observed = 0, seen = 0, count = 0, sample = 0;
  let triples = [], rest = [], actual, seed, foreign, roster, active;
  function fresh(set,value) {
    assert.ok(!set.has(value),path);
    set.add(value);
  }
  function entry() {
    assert.ok(index < jobs.length,path);
    return jobs[index];
  }
  const flags = () => entry().name === "Array" ? 3 : 2;
  function inputs(xs) {
    equal(xs.length,actual.length);
    for (let i=0;i<xs.length;i++) equal(xs[i],actual[i]);
  }
  function capture(xs) {
    const {name,args,source} = entry();
    equal(xs.length,args.length);
    actual = args.slice();
    if (source === "executor") {
      equal(typeof xs[0],"function");
      equal(xs[0].length,1);
      equal(Object.hasOwn(xs[0],"prototype"),false);
      actual[0] = xs[0];
    } else if (source === "literal") {
      const base = originals.get("RegExp").value.prototype;
      equal(proto(xs[0]),base);
      equal(Reflect.apply(base.test,xs[0],["Regexp Argument"]),true);
      equal(xs[0].flags,"");
      actual[0] = xs[0];
    } else if (source) {
      if (source === "foreign") {
        equal(proto(xs[0]),foreign.ArrayBuffer.prototype);
        assert.notEqual(proto(xs[0]),originals.get("ArrayBuffer").value.prototype,path);
        equal(xs[0].byteLength,0);
        fresh(seeds,xs[0]);
      } else {
        equal(xs[0],seed);
        equal(proto(seed),originals.get(source === "view" ? name : "ArrayBuffer").value.prototype);
      }
      actual[0] = xs[0];
    }
    inputs(xs);
  }
  function inputArray(self) {
    if (!count) capture(self);
    inputs(self);
    for (let i=0;i<self.length;i++) equal(Object.hasOwn(self,i),true);
    equal(observed,count < 3 ? 0 : 1+flags());
    equal(made,count < 3 ? 0 : count < 5 ? 1 : 2);
    if (count === 3) equal(self,rest[0]);
    else if (count === 5) equal(self,rest[4]);
    else {
      fresh(arrays,self);
      rest[count] = self;
    }
  }
  function observeInstance(name,ctor,v,position) {
    equal(proto(v),ctor.prototype);
    equal(ctor.prototype.constructor,ctor);
    equal(Array.isArray(v),name === "Array");
    if (position) {
      const expected = position === 1 ? "A" : "B";
      equal(Object.hasOwn(v,"prop"),false);
      const d = own(ctor.prototype,"prop");
      equal(d.value,expected);
      assert.ok(d.configurable && d.writable && d.enumerable,path);
      equal(v.prop,expected);
    }
    if (name === "DataView") {
      equal(v.buffer,actual[0]);
      equal(v.byteOffset,0); equal(v.byteLength,0);
    } else if (name === "Array") {
      const length = actual.length === 1 && typeof actual[0] === "number";
      equal(v.length,length ? actual[0] : actual.length);
      for (let i=0;i<v.length;i++) {
        equal(Object.hasOwn(v,i),!length);
        if (!length) equal(v[i],actual[i]);
      }
    } else if (columns.includes(name)) {
      equal(ArrayBuffer.isView(v),true);
      equal(v.length,actual[0] === 5 ? 5 : 0);
      if (entry().source === "buffer") equal(v.buffer,actual[0]);
      if (entry().source === "view") assert.notEqual(v.buffer,actual[0].buffer,path);
    } else if (name === "Function") {
      equal(typeof v,"function");
      equal(v.name,"anonymous"); equal(v.length,0);
    } else if (name === "ArrayBuffer" || name === "SharedArrayBuffer") equal(v.byteLength,0);
  }
  function construct(name,fn,args,ctor) {
    equal(active,undefined);
    const head = entry();
    const proxy = wrapped.get(name);
    if (ctor === proxy) {
      equal(count,0); equal(observed,0); equal(made,0);
      assert.ok(head.source === "view" || head.source === "buffer",path);
      equal(name,head.source === "view" ? head.name : "ArrayBuffer");
      equal(seed,undefined); equal(args.length,0);
      seed = Reflect.construct(fn,args,ctor);
      equal(seed.byteLength,0);
      fresh(seeds,seed);
      return seed;
    }
    equal(name,head.name);
    equal(count,[3,5,6][made]); equal(observed,made ? 1+flags() : 0);
    equal(ctor.name,["sub","sub1","sub2"][made]);
    equal(ctor.length,0);
    equal(proto(ctor),proxy);
    equal(proto(ctor.prototype),fn.prototype);
    fresh(newTargets,ctor); fresh(protos,ctor.prototype);
    inputs(args);
    const result = Reflect.construct(fn,args,ctor);
    equal(Object.hasOwn(result,"called"),false);
    observeInstance(name,ctor,result,made);
    fresh(born,result);
    triples[made++] = result;
    return result;
  }
  for (const name of new Set(jobs.map(x=>x.name))) {
    const d = own(ctx,name);
    assert.ok(d.writable && d.configurable && typeof d.value === "function",path);
    originals.set(name,d);
    const proxy = new Proxy(d.value,{construct:(fn,args,ctor)=>construct(name,fn,args,ctor)});
    wrapped.set(name,proxy);
    Object.defineProperty(ctx,name,{...d,value:proxy});
  }
  equal("$262" in ctx,false);
  const host = Object.freeze({
    __proto__:null,
    createRealm(...args) {
      equal(this,host); equal(args.length,0);
      equal(++sample,1);
      equal(entry().source,"foreign");
      equal(made,0); equal(count,0); equal(observed,0);
      const context = scriptContext({codeGeneration:{strings:false,wasm:false}});
      foreign = new Script("globalThis").runInContext(context,{timeout:1000});
      for (const name of ["ArrayBuffer","Function","Object","DataView"]) {
        equal(typeof foreign[name],"function");
        assert.notEqual(foreign[name],originals.get(name).value,path);
      }
      equal("assert" in foreign,false);
      equal("$262" in foreign,false);
      return Object.freeze({__proto__:null,global:foreign});
    }
  });
  Object.setPrototypeOf(host.createRealm,null);
  Object.freeze(host.createRealm);
  Object.defineProperty(ctx,"$262",{value:host});
  A[iter] = new Proxy(defaultValues,{apply(fn,self,args) {
    equal(active,undefined);
    equal(proto(self),A); equal(args.length,0);
    const table = self.length === columns.length;
    if (table) {
      equal(roster,undefined); equal(index,begin); equal(count,0);
      fresh(arrays,self); roster = self;
    } else {
      assert.ok(count < 6,path);
      inputArray(self);
      active = self;
    }
    const it = Reflect.apply(fn,self,args);
    fresh(iterators,it);
    let at = 0;
    Object.defineProperty(it,"next",{value:new Proxy(it.next,{apply(next,recv,argv) {
      equal(recv,it); equal(argv.length,0);
      assert.ok(at <= self.length,path);
      if (table) {
        equal(active,undefined); equal(index,begin+4*at);
        equal(count,0); equal(observed,0); equal(made,0);
      } else equal(active,self);
      const result = Reflect.apply(next,recv,argv);
      fresh(pulls,result);
      equal(proto(result),O);
      const done = at === self.length;
      equal(result.done,done);
      equal(result.value,done ? undefined : table ? wrapped.get(columns[at]) : actual[at]);
      at++;
      if (done && !table) { active = undefined; count++; }
      return result;
    }})});
    return it;
  }});
  ctx.assert.sameValue = new Proxy(check,{apply(fn,self,args) {
    equal(active,undefined); equal(self,ctx.assert); equal(args.length,2);
    const split = 1+flags(), threshold = split+flags();
    equal(count,observed < split ? 3 : 6);
    equal(made,observed < split ? 1 : 3);
    const expected = observed < threshold ? true : (observed-threshold)%2 ? "B" : "A";
    equal(args[0],expected); equal(args[1],expected);
    const d = own(triples[0],"called");
    assert.ok(d.value && d.writable && d.enumerable && d.configurable,path);
    if (observed >= threshold) equal(triples[1+(observed-threshold)%2].prop,expected);
    const answer = Reflect.apply(fn,self,args);
    equal(answer,undefined);
    observed++; seen++;
    if (observed === threshold+20) {
      index++;
      count = made = observed = 0;
      actual = seed = undefined;
      rest = []; triples = [];
    }
    return answer;
  }});
  return output => {
    ctx.assert.sameValue = check; A[iter] = defaultValues;
    for (const [name,d] of originals) Object.defineProperty(ctx,name,d);
    equal(output,undefined);
    equal(active,undefined); equal(index,jobs.length); equal(sample,1);
    equal(count,0); equal(observed,0); equal(made,0);
    equal(newTargets.size,jobs.length*3);
    equal(protos.size,newTargets.size); equal(born.size,newTargets.size);
    equal(seeds.size,20); equal(arrays.size,4*jobs.length+1);
    equal(iterators.size,6*jobs.length+1);
    equal(pulls.size,columns.length+1+6*jobs.reduce((n,j)=>n+j.args.length+1,0));
    equal(seen,shared ? spec.probes : spec.unshared);
  };
});
