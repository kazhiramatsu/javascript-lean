import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/staging/sm/class/boundFunctionSubclassing.js",{"sha256":"b4395f56af2927ac9b25a793c3b83979927c33f5e50b0014c2d5314e5c865b7a","kind":"both","probes":79,"profile":"smClassBound","dynamic":true}],
]);

const gate = pinned(cases, new Map([
  ["smClassBound", { flags: [], modes: ["sloppy", "strict"] }]
]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smClassBound") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

// Use the same intrinsic bind and keep every returned wrapper untouched.
// The two spread sources grow in place. An iterator and all of its
// iterator-result objects must be fresh on each expansion.
export const smClassBound = makeObserver(cases,(ctx,row,mode,spec,source) => {
  gate.requireSource(row,spec,source);
  const {path} = row;
  const F = ctx.Function.prototype, A = ctx.Array.prototype, O = ctx.Object;
  const wrappers = new Set(), receivers = new Set(), arrays = new Set();
  const protos = new Set(), iters = new Set(), results = new Set(), classes = new Set();
  const iterator = ctx.Symbol.iterator;
  const bind = F.bind, push = A.push, values = A[iterator];
  const set = O.setPrototypeOf, get = O.getPrototypeOf, check = ctx.assert.sameValue;
  const first = [[true,true],[7,7],[null,null],[4,4]];
  let func, inst, original, rebound, current, child, inner, expected;
  let phase = "ready", seen = 0, i = 0, j = 0, sets = 0, gets = 0, pushes = 0;
  let array, length;
  const equal = (x,y) => assert.equal(x,y,path);
  function fresh(set,x) {
    assert.ok(!set.has(x),path);
    set.add(x);
  }
  function dense(xs,n) {
    equal(Object.getPrototypeOf(xs),A);
    equal(xs.length,n);
    for (let k=0;k<n;k++) {
      equal(Object.hasOwn(xs,k),true);
      equal(xs[k],k);
    }
  }
  F.bind = new Proxy(bind,{apply(fn,self,args) {
    if (seen < 4) {
      equal(phase,"ready");
      equal(seen,original ? 2 : 0);
      equal(args.length,2);
      equal(Object.getPrototypeOf(args[0]),O.prototype);
      equal(args[0].bar,original ? 1 : 3);
      equal(args[1],original ? 3 : 4);
      fresh(receivers,args[0]);
      if (seen === 0) {
        inst = self;
        func = Object.getPrototypeOf(inst).constructor;
        equal(typeof inst,"function");
        equal(inst.name,"anonymous");
        equal(inst.length,1);
        equal(Object.getPrototypeOf(func),ctx.Function);
        equal(Object.getPrototypeOf(func.prototype),F);
        equal(inst.prototype.constructor,inst);
      } else {
        equal(sets,1);
        equal(self,inst);
        equal(Object.getPrototypeOf(inst),null);
        equal(self.bind,undefined);
      }
    } else {
      equal(phase,"done");
      equal(array,ctx.boundArgs);
      equal(self,ctx.toBind);
      equal(Object.getPrototypeOf(self),F);
      equal(args.length,i+2);
      equal(args[0],undefined);
      for (let k=0;k<=i;k++) equal(args[1+k],k);
    }
    const wrapper = Reflect.apply(fn,self,args);
    fresh(wrappers,wrapper);
    equal(Object.getPrototypeOf(wrapper),Object.getPrototypeOf(self));
    equal(Object.hasOwn(wrapper,"prototype"),false);
    equal(wrapper.name,seen < 4 ? "bound anonymous" : "bound toBind");
    equal(wrapper.length,0);
    if (seen === 0) original = wrapper;
    else if (seen === 2) rebound = wrapper;
    else { current = wrapper; child = inner = undefined; j = 0; }
    phase = "ready";
    return wrapper;
  }});
  O.setPrototypeOf = new Proxy(set,{apply(fn,self,args) {
    equal(sets++,0); equal(self,O); equal(seen,2); equal(phase,"ready");
    equal(args.length,2); equal(args[0],inst); equal(args[1],null);
    equal(Object.getPrototypeOf(inst),func.prototype);
    const out = Reflect.apply(fn,self,args);
    equal(out,inst);
    equal(Object.getPrototypeOf(out),null);
    equal(Object.getPrototypeOf(original),func.prototype);
    return out;
  }});
  A.push = new Proxy(push,{apply(fn,self,args) {
    equal(phase,"ready");
    assert.ok(seen >= 4 && i < 5,path);
    if (!current) {
      equal(self,ctx.boundArgs);
      if (!i) fresh(arrays,self);
      length = i;
    } else {
      if (!inner) { fresh(arrays,self); inner = self; }
      equal(self,inner);
      length = j;
    }
    dense(self,length);
    equal(args.length,1); equal(args[0],length);
    const out = Reflect.apply(fn,self,args);
    equal(out,++length);
    dense(self,length);
    pushes++; array = self; phase = "pushed";
    return out;
  }});
  A[iterator] = new Proxy(values,{apply(fn,self,args) {
    equal(phase,"pushed"); equal(self,array); equal(args.length,0);
    const it = Reflect.apply(fn,self,args);
    fresh(iters,it);
    phase = "pulling";
    let index = 0;
    Object.defineProperty(it,"next",{value:new Proxy(it.next,{apply(next,recv,argv) {
      equal(phase,"pulling"); equal(recv,it); equal(argv.length,0);
      const r = Reflect.apply(next,recv,argv);
      fresh(results,r); equal(Object.getPrototypeOf(r),O.prototype);
      const done = index === length;
      equal(r.done,done); equal(r.value,done ? undefined : index);
      if (done) phase = "done";
      index++;
      return r;
    }})});
    return it;
  }});
  O.getPrototypeOf = new Proxy(get,{apply(fn,self,args) {
    equal(self,O); equal(args.length,1);
    const result = Reflect.apply(fn,self,args);
    if (!gets++) {
      equal(phase,"ready"); equal(seen,2); equal(args[0],rebound); equal(result,null);
    } else {
      equal(phase,"done"); equal(array,inner); equal(seen,4+15*i+j);
      fresh(receivers,args[0]);
      assert.deepEqual(Reflect.ownKeys(args[0]),[],path);
      equal(Object.getPrototypeOf(args[0]),result);
      if (!j) {
        child = result.constructor;
        fresh(classes,child);
        fresh(protos,result);
        fresh(protos,current.prototype);
        equal(Object.getPrototypeOf(child),current);
        equal(Object.getPrototypeOf(result),current.prototype);
        equal(Object.getPrototypeOf(current.prototype),O.prototype);
        const d = Object.getOwnPropertyDescriptor(current,"prototype");
        assert.ok(d.writable && d.enumerable && d.configurable,path);
        assert.deepEqual(Reflect.ownKeys(current.prototype),[],path);
      }
      equal(result,child.prototype);
      expected = result;
      phase = "compare";
    }
    return result;
  }});
  ctx.assert.sameValue = new Proxy(check,{apply(fn,self,args) {
    equal(self,ctx.assert); equal(args.length,2);
    if (seen < 4) {
      equal(args[0],first[seen][0]); equal(args[1],first[seen][1]);
    } else {
      equal(phase,"compare"); equal(args[0],expected); equal(args[1],expected);
      phase = "ready";
      if (++j === 15) { i++; current = undefined; }
    }
    seen++;
    return Reflect.apply(fn,self,args);
  }});
  return output => {
    F.bind = bind; A.push = push; A[iterator] = values;
    O.setPrototypeOf = set; O.getPrototypeOf = get; ctx.assert.sameValue = check;
    equal(output,undefined); equal(seen,spec.probes); equal(phase,"ready");
    equal(i,5); equal(j,15); equal(sets,1); equal(gets,76); equal(pushes,80);
    equal(wrappers.size,7); equal(receivers.size,77); equal(arrays.size,6);
    equal(protos.size,10); equal(classes.size,5); equal(iters.size,80);
    equal(results.size,15+5+5*(120+15));
    dense(ctx.boundArgs,5);
    const state = new Script("[func,inst,bound]").runInContext(ctx,{timeout:1000});
    equal(state[0],func); equal(state[1],inst); equal(state[2],rebound);
    equal(Object.getPrototypeOf(original),func.prototype);
    equal(Object.getPrototypeOf(inst),null); equal(Object.getPrototypeOf(rebound),null);
  };
});
