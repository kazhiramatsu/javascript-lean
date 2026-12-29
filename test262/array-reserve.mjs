import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";

const cases = new Map([
  ["test/built-ins/Array/prototype/map/create-non-array-invalid-len.js", {digest:"d5afce33802584b6f12feecbdcd3f5e5169320d357e71b54667e8edaf753ce35",method:"map",form:"plain"}],
  ["test/built-ins/Array/prototype/map/create-species-undef-invalid-len.js", {digest:"9d8f8aba82e2c6597bbe5781cccadd5c911873a74f2c2277368ad47d92cb2a20",method:"map",form:"proxy"}],
  ["test/built-ins/Array/prototype/slice/create-non-array-invalid-len.js", {digest:"f882459d9379ad5f45fa8564c3d3b4dfd7088562638f3af27858e074b6adaf42",method:"slice",form:"accessor"}],
  ["test/built-ins/Array/prototype/slice/create-proxied-array-invalid-len.js", {digest:"c52406c83691de6bb1b87680515f66d4c50b8bcbc62f5b7becc1ba84e40eafd9",method:"slice",form:"proxy"}],
  ["test/built-ins/Array/prototype/splice/create-non-array-invalid-len.js", {digest:"5e83493a02f9b542f1a599bc4a1f06eed9fb65ca0c3a0246ab1994c58989388b",method:"splice",form:"accessor"}],
  ["test/built-ins/Array/prototype/splice/create-species-undef-invalid-len.js", {digest:"a679d1b4f6571e5dd254ec295c34ec7aab4f241319e9ec55d05456d66a66c881",method:"splice",form:"proxy"}],
  ["test/built-ins/Array/prototype/toReversed/length-exceeding-array-length-limit.js", {digest:"cc92a783ec0975d3b704f4b3e1139731d1fe42726ce18bf2676bf1abefb5182c",method:"toReversed",form:"copy"}],
  ["test/built-ins/Array/prototype/toSorted/length-exceeding-array-length-limit.js", {digest:"67c9a67144cc0c8bcd7e50ebace4eba90459e365f19c3c36419826c22064e451",method:"toSorted",form:"copy"}],
  ["test/built-ins/Array/prototype/toSpliced/length-exceeding-array-length-limit.js", {digest:"c21e45fa796cb18144eca3e95141e960645151af71af6d29f65dd2cdf7a9eedd",method:"toSpliced",form:"copy"}],
  ["test/built-ins/Array/prototype/with/length-exceeding-array-length-limit.js", {digest:"36eb0dff49d074cc7b31f3b92bf2a59ca08102cfb9eaecb3f5c5880a4780aa0f",method:"with",form:"copy"}],
]);
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

export const arrayReservePaths = Array.from(cases.keys());
export function arrayReserveProfile(path) {
  if (cases.has(path)) return "arrayReserve";
}
export function validateArrayReserve(row,profile) {
  const {path} = row;
  assert.equal(profile,"arrayReserve",path);
  assert.equal(profile,arrayReserveProfile(path),path);
  const {form,digest} = cases.get(path);
  assert.equal(row.sha256,digest,path);
  const features = form === "copy" ? ["change-array-by-copy","exponentiation"] :
    form === "proxy" ? ["Proxy"] : [];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],features,[],Array.from(helpers.keys())],path);
}

const high = 4294967296;
const cap = 9007199254740991;
function schedule({method},ctx) {
  if (method === "toSpliced") {
    return [high,high-1,high,high+1,4503599627370494,cap,cap+1,cap+1].map((length,k) =>
      ({length,args:k ? [0,0,1] : [0,0],error:k<5 ? ctx.RangeError : ctx.TypeError}));
  }
  const args = method === "map" ? [ctx.cb] : method === "with" ? [0,0] :
    method === "splice" ? [0] : [];
  return [{length:high,args,error:ctx.RangeError}];
}

function observe(ctx,path,info) {
  const {form,method} = info;
  const proxy = form === "proxy";
  const copy = form === "copy";
  const events = [];
  const errors = new Set();
  let index = 0, powers = 0, checks = 0;
  let ready = false, inCall = false, assigned = false, constructed = false;
  let observed;
  const descriptor = Object.getOwnPropertyDescriptor;
  const exact = (v,w) => assert.equal(v,w,path);

  if (!copy) {
    ctx.Math.pow = new Proxy(ctx.Math.pow,{apply(fn,self,args) {
      exact(self,ctx.Math);
      assert.deepEqual(Array.from(args),[2,32],path);
      const n = Reflect.apply(fn,self,args);
      exact(n,high);
      powers++;
      return n;
    }});
  }
  if (proxy) {
    const desc = descriptor(ctx.Array,Symbol.species);
    Object.defineProperty(ctx.Array,Symbol.species,{...desc,get:new Proxy(desc.get,{
      apply(fn,self,args) {
        const chosen = Reflect.apply(fn,self,args);
        if (inCall) {
          exact(self,ctx.Array);
          exact(chosen,ctx.Array);
          exact(args.length,0);
          events.push("species");
        }
        return chosen;
      }
    })});
    ctx.Proxy = new Proxy(ctx.Proxy,{construct(C,args,nt) {
      exact(constructed,false);
      constructed = true;
      const [target,handler] = args;
      exact(target,ctx.array);
      exact(target.length,0);
      exact(args.length,2);
      for (const name of ["get","set"]) {
        handler[name] = new Proxy(handler[name],{apply(fn,self,values) {
          exact(self,handler);
          exact(values[0],target);
          exact(name,"get");
          exact(values.length,3);
          exact(values[2],ctx.proxy);
          exact(inCall,true);
          const value = Reflect.apply(fn,self,values);
          events.push(values[1]);
          exact(value,values[1] === "length" ? high : ctx.Array);
          return value;
        }});
      }
      return Reflect.construct(C,args,nt);
    }});
  }
  if (form === "accessor") {
    ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{apply(fn,self,args) {
      exact(assigned,false);
      assigned = true;
      exact(args[1],"length");
      const d = args[2];
      for (const name of ["get","set"]) {
        d[name] = new Proxy(d[name],{apply(accessor,r,xs) {
          exact(r,ctx.obj);
          exact(name,"get");
          exact(xs.length,0);
          exact(inCall,true);
          events.push("length");
          const v = Reflect.apply(accessor,r,xs);
          exact(v,high);
          return v;
        }});
      }
      return Reflect.apply(fn,self,args);
    }});
  }
  const key = proxy ? "proxy" : copy ? "arrayLike" : "obj";
  ctx.Array.prototype[method] = new Proxy(ctx.Array.prototype[method],{apply(fn,self,args) {
    if (self !== ctx[key]) return Reflect.apply(fn,self,args);
    exact(ready,true);
    exact(inCall,false);
    const expected = schedule(info,ctx)[index];
    assert.ok(expected,path);
    assert.deepEqual(Array.from(args),expected.args,path);
    if (copy || form === "plain") {
      const own = descriptor(self,"length");
      exact(own.value,expected.length);
      exact(own.writable,true);
      // Monitor reads in the second realm only. Restore the writable
      // data property before any later source assignment.
      Object.defineProperty(self,"length",{configurable:true,enumerable:true,
        get() { events.push("length"); return own.value; }});
      try {
        return forward(fn,self,args,expected);
      } finally {
        Object.defineProperty(self,"length",own);
      }
    }
    return forward(fn,self,args,expected);
  }});
  function forward(fn,self,args,expected) {
    inCall = true;
    try {
      const result = Reflect.apply(fn,self,args);
      assert.fail(path + " returned " + typeof result);
    } catch (err) {
      inCall = false;
      exact(err.constructor,expected.error);
      exact(Object.getPrototypeOf(err),expected.error.prototype);
      assert.deepEqual(events.splice(0),proxy ? ["length","constructor","species"] : ["length"],path);
      errors.add(err);
      observed = err;
      index++;
      throw err;
    }
  }
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    const before = index;
    exact(ready,false);
    const spec = schedule(info,ctx)[index];
    assert.ok(spec,path);
    exact(args[0],spec.error);
    ready = true;
    observed = undefined;
    const answer = Reflect.apply(fn,self,args);
    exact(index,before+1);
    exact(observed.constructor,spec.error);
    exact(errors.size,index);
    ready = false;
    return answer;
  }});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    exact(args[0],0);
    exact(args[1],0);
    checks++;
    return Reflect.apply(fn,self,args);
  }});
  return completion => {
    exact(completion,undefined);
    exact(constructed,proxy);
    exact(assigned,form === "accessor");
    exact(index,schedule(info,ctx).length);
    exact(powers,copy ? 0 : 1);
    exact(checks,copy ? 0 : proxy && method === "map" ? 2 : 1);
    exact(inCall || ready || events.length > 0,false);
  };
}

function fresh(row,harness) {
  const ctx = scriptContext();
  for (const name of row.harness)
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  return ctx;
}

export function observeArrayReserve({row,source,profile},harness) {
  validateArrayReserve(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = cases.get(row.path);
  for (const mode of row.modes) {
    const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
    const program = new Script(raw,{filename:row.path});
    const run = ctx => program.runInContext(ctx,{timeout:1000});
    assert.equal(run(fresh(row,harness)),undefined,row.path);
    const ctx = fresh(row,harness);
    if (info.form === "copy") {
      const powers = info.method === "toSpliced" ? [[32,high],[52,4503599627370496],[53,cap+1]] :
        [[32,high]];
      for (const [k,want] of powers)
        assert.equal(new Script("2 ** " + k).runInContext(ctx,{timeout:1000}),want,row.path);
    }
    const check = observe(ctx,row.path,info);
    check(run(ctx));
  }
  return row.modes.length;
}
