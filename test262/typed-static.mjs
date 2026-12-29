import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const paths = /^test\/built-ins\/(TypedArray|TypedArrayConstructors)\/(from|of)\/(BigInt\/)?([^/]+)\.js$/;
const iterator = ["@@iterator","open","next","advance"];
const fromCases = new Map([
  ["arylk-get-length-error",["@@iterator","length"]],
  ["arylk-to-length-error",["@@iterator","length","@@toPrimitive","valueOf","convert"]],
  ["iter-access-error",["@@iterator"]],
  ["iter-invoke-error",iterator.slice(0,2)],
  ["iter-next-error",iterator],
  ["iter-next-value-error",[...iterator,"done","value"]],
  ["mapfn-is-not-callable",[]],
]);
const bothCases = new Set(["custom-ctor","custom-ctor-does-not-instantiate-ta-throws",
  "invoked-as-func","this-is-not-constructor"]);

const valuesCases = {
  from: ["mapfn-abrupt-completion","new-instance-from-ordinary-object","new-instance-from-sparse-array",
    "new-instance-with-mapfn","new-instance-without-mapfn","property-abrupt-completion","source-value-is-symbol-throws"],
  of: ["new-instance","argument-is-symbol-throws"]
};

function mapPlan(path,method,big,stem) {
  if (method !== "from") return;
  let mode = "";
  switch (stem) {
    case "mapfn-this-without-thisarg-non-strict": mode = "Sloppy"; break;
    case "mapfn-this-without-thisarg-strict": mode = "Strict"; break;
    case "mapfn-arguments":
    case "mapfn-this-with-thisarg": break;
    default: return;
  }
  return {path,method,big,stem,mode,profile:"typedStaticMap"+mode};
}

function valuesPlan(path,method,big,stem) {
  const split = !big && ["nan-conversion","new-instance-from-zero",
    "new-instance-from-ordinary-object","new-instance-from-sparse-array"].includes(stem);
  const symbol = stem === "argument-is-symbol-throws" || stem === "source-value-is-symbol-throws";
  const custom = stem === "new-instance-using-custom-ctor";
  const values = stem === "new-instance-from-ordinary-object" ||
    (!big && stem === "new-instance-from-sparse-array");
  if (!valuesCases[method].includes(stem) && !custom && stem !== "new-instance-empty" &&
      (big || !["nan-conversion","new-instance-from-zero"].includes(stem))) return;
  return {path,method,big,stem,split,symbol,custom,values,profile:"typedStaticValues"};
}

function plan(path) {
  const m = paths.exec(path);
  if (!m) return;
  const [,kind,method,group,stem] = m;
  const inside = kind === "TypedArrayConstructors", big = !!group;
  if (!inside && big) return;
  const short = stem === "custom-ctor-returns-smaller-instance-throws";
  if (inside && (short || stem === "custom-ctor-returns-other-instance"))
    return {path,method,big,stem,short,profile:"typedStaticCustom"};
  if (inside && stem === (method === "from" ? "set-value-abrupt-completion" : "argument-number-value-throws"))
    return {path,method,big,stem,failure:true,profile:"typedStaticAbrupt"};
  const valueInfo = inside && (mapPlan(path,method,big,stem) || valuesPlan(path,method,big,stem));
  if (valueInfo) return valueInfo;
  const from = method === "from";
  if ((!from || !fromCases.has(stem)) && (!inside || !bothCases.has(stem))) return;
  const mapper = stem === "mapfn-is-not-callable";
  const custom = stem.startsWith("custom-ctor");
  const raises = (fromCases.has(stem) && !mapper) || stem === "custom-ctor";
  const events = custom ? [...(from ? [...iterator,"done"] : []),"construct"] : (fromCases.get(stem) ?? []);
  return {path,inside,big,method,from,stem,mapper,custom,raises,events,profile:"typedStaticGate"};
}

export const typedStaticProfile = path => plan(path)?.profile;

export function typedStaticMetadata(row,profile) {
  const {path} = row;
  const info = plan(path);
  assert.ok(info,path);
  assert.equal(profile,info.profile,path);
  const {big,stem,mapper} = info;
  const features = [...(big ? ["BigInt"] : []),...(info.values ? ["Array.prototype.values"] : []),
    ...(mapper || info.symbol ? ["Symbol"] : []),
    ...(mapper || stem.startsWith("iter-") ||
      (profile === "typedStaticCustom" && info.method === "from") ? ["Symbol.iterator"] : []),"TypedArray"];
  const [flags,modes] = info.mode === "Strict" ? [["onlyStrict"],["strict"]] :
    info.mode === "Sloppy" ? [["noStrict"],["sloppy"]] : [[],["sloppy","strict"]];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,flags,modes,features,["testTypedArray.js"],[...helpers.keys()]],path);
}

function capture(state,fn) {
  try {
    return fn();
  } catch (error) {
    state.error ??= error;
    throw error;
  }
}

const stages = {
  "@@iterator":["open","iterator"],
  next:["advance","result"],
  valueOf:["convert",null],
};

// Keep the original receiver of every accessor and native call. Do not
// request iterator values, length, or coercion methods from the observer.
function watched(state,target,role) {
  const {path,log} = state;
  const proxy = new Proxy(target,{
    get(original,key,self) {
      assert.equal(self,proxy,path);
      const event = key === Symbol.iterator ? "@@iterator" :
        key === Symbol.toPrimitive ? "@@toPrimitive" : key;
      log.push(event);
      const value = capture(state,() => Reflect.get(original,key,original));
      if (role === "source" && key === "length" && value !== null && typeof value === "object")
        return watched(state,value,"offset");
      if (typeof value !== "function") return value;
      const [step,nextRole] = stages[event];
      return new Proxy(value,{
        apply(fn,receiver,args) {
          assert.equal(receiver,proxy,path);
          assert.equal(args.length,0,path);
          log.push(step);
          const v = capture(state,() => Reflect.apply(fn,original,args));
          return nextRole ? watched(state,v,nextRole) : v;
        }
      });
    }
  });
  return proxy;
}

function observeCtor(info,state,target) {
  const {path,from} = info;
  const candidate = new Proxy(target,{
    construct(fn,args,newTarget) {
      assert.equal(newTarget,candidate,path);
      assert.deepEqual(Array.from(args),[from ? 0 : 1],path);
      state.log.push("construct");
      const value = capture(state,() => Reflect.construct(fn,args,fn));
      assert.equal(Object.getPrototypeOf(value),fn.prototype,path);
      assert.equal(ArrayBuffer.isView(value),false,path);
      return value;
    }
  });
  return candidate;
}

function checkMapper(ctx,arg,index,path) {
  switch (index) {
    case 0: assert.equal(arg,null,path); break;
    case 1: assert.equal(arg,42,path); break;
    case 2: assert.equal(arg,"",path); break;
    case 3: assert.equal(Object.getPrototypeOf(arg),ctx.Object.prototype,path); break;
    case 4: assert.ok(Array.isArray(arg) && arg.length === 0,path); break;
    case 5: assert.equal(arg,true,path); break;
    case 6: assert.equal(typeof arg,"symbol",path); break;
    default: assert.fail(path);
  }
}

function observeCall(ctx,info,caller,fn,self,args) {
  const {path,method,from,stem,custom,mapper,big,raises,events} = info;
  const state = {path,log:[]};
  const actual = args.slice();
  if (stem === "invoked-as-func") assert.equal(self,undefined,path);
  else if (stem === "this-is-not-constructor") assert.equal(self,ctx.m,path);
  else if (custom) self = observeCtor(info,state,self);
  else assert.equal(self,caller.ctor,path);
  if (from) {
    assert.equal(args.length,mapper ? 2 : 1,path);
    const src = args[0];
    if (fromCases.has(stem)) assert.equal(src,stem.startsWith("iter-") ? ctx.iter : ctx.arrayLike,path);
    else assert.ok(Array.isArray(src) && src.length === 0,path);
    if (mapper) checkMapper(ctx,args[1],caller.count,path);
    actual[0] = watched(state,src,"source");
  } else if (custom) assert.deepEqual(Array.from(args),[big ? 42n : 42],path);
  else if (stem === "invoked-as-func") assert.equal(args.length,0,path);
  else if (big) assert.deepEqual(Array.from(args),[0n],path);
  else assert.ok(args.length === 1 && Array.isArray(args[0]) && args[0].length === 0,path);
  assert.equal(fn.name,method,path);
  let thrown;
  try {
    Reflect.apply(fn,self,actual);
  } catch (error) {
    thrown = error;
  }
  assert.equal(thrown?.constructor,raises ? ctx.Test262Error : ctx.TypeError,path);
  if (raises) assert.equal(thrown,state.error,path);
  else assert.equal(state.error,undefined,path);
  assert.deepEqual(state.log,events,path);
  caller.count++;
  throw thrown;
}


function lifecycle(info,ctx) {
  const {stem,big} = info;
  if (info.mode !== undefined) {
    const explicit = stem === "mapfn-this-with-thisarg", pair = stem === "mapfn-arguments";
    const identity = big && info.mode === "Sloppy";
    return {map:true,explicit,pair,xs:identity ? [42n,43n] : pair ? [42,43,44] : [42,43],
      answer:x => identity ? x : big ? 0n : undefined};
  }
  const to = x => big ? BigInt(x) : x;
  switch (stem) {
    case "new-instance-empty": return {xs:[]};
    case "nan-conversion": return {xs:[NaN,undefined]};
    case "new-instance-from-zero": return {xs:[-0,0]};
    case "new-instance-from-ordinary-object":
      return {xs:big ? [42n,44n] : [42,undefined,44,undefined],like:true};
    case "new-instance-from-sparse-array":
      return {xs:big ? [undefined,42n] : [undefined,undefined,42,undefined,44,undefined],type:big};
    case "new-instance": return {xs:big ? [42n,43n,0n] : [42,43,null]};
    case "new-instance-with-mapfn": return {xs:[42,43,42].map(to),map:true};
    case "new-instance-using-custom-ctor":
    case "new-instance-without-mapfn": return {xs:[42,43,42].map(to)};
    case "argument-is-symbol-throws":
    case "source-value-is-symbol-throws": return {xs:[ctx.s],type:true};
    case "property-abrupt-completion": return {xs:Array(2),like:true,test:true};
    case "mapfn-abrupt-completion": return {xs:[to(42),undefined],like:true,map:true,test:true};
    default: assert.fail(info.path);
  }
}

function sequence(from,p) {
  const events = [];
  if (from) {
    if (p.like) events.push("@@iterator","length");
    else {
      events.push("@@iterator","open","next");
      for (let i=0; i<p.xs.length; ++i) events.push("advance","done","value");
      events.push("advance","done");
    }
  }
  events.push("construct");
  if (p.like) events.push("0");
  if (p.test) {
    if (p.map) events.push("mapper");
    return events;
  }
  for (let i=0; i<p.xs.length; ++i) {
    if (i && p.like) events.push(String(i));
    if (p.map) events.push("mapper");
  }
  return events;
}

// The mapper Proxy receives the raw this argument. Look inside the sole
// push in the original mapper to observe its effective this after binding.
function mappedValue(ctx,info,p,state,i,fn,self,args) {
  const {path,mode} = info;
  let count = 0;
  const proto = ctx.Array.prototype;
  const native = proto.push;
  proto.push = new Proxy(native,{
    apply(push,results,items) {
      assert.equal(count++,0,path);
      assert.ok(Array.isArray(results),path);
      if (i === 0) state.results = results;
      assert.equal(results,state.results,path);
      assert.equal(results.length,i,path);
      assert.equal(items.length,1,path);
      if (p.pair) {
        const record = items[0];
        assert.deepEqual(Reflect.ownKeys(record),["kValue","k","argsLength"],path);
        assert.deepEqual([record.kValue,record.k,record.argsLength],[args[0],args[1],2],path);
      } else {
        if (mode === "Sloppy") assert.equal(ctx.global,ctx.globalThis,path);
        const expected = p.explicit ? ctx.thisArg : mode === "Sloppy" ? ctx.global : undefined;
        assert.equal(items[0],expected,path);
      }
      const out = Reflect.apply(push,results,items);
      assert.equal(out,i+1,path);
      assert.equal(results[i],items[0],path);
      return out;
    }
  });
  try {
    const answer = Reflect.apply(fn,self,args);
    assert.equal(count,1,path);
    assert.equal(answer,p.answer(args[0]),path);
    return answer;
  } finally {
    proto.push = native;
  }
}

function valuesCall(ctx,info,C,fn,self,args) {
  const {path,method,custom,big,stem} = info;
  const from = method === "from";
  const p = lifecycle(info,ctx);
  const state = {path,log:[]};
  const size = p.xs.length;
  assert.equal(fn.name,method,path);
  assert.equal(self === C,!custom,path);
  if (info.symbol) assert.equal(typeof ctx.s,"symbol",path);
  const actual = args.slice();
  let mapped = 0, created;
  if (from) {
    assert.equal(args.length,p.explicit ? 3 : p.map ? 2 : 1,path);
    if (p.explicit) {
      assert.ok(ctx.thisArg && typeof ctx.thisArg === "object",path);
      assert.equal(args[2],ctx.thisArg,path);
    }
    const src = args[0];
    assert.equal(Array.isArray(src),!p.like,path);
    assert.equal(src.length,size,path);
    for (let i=0; i<size; ++i) {
      const d = Object.getOwnPropertyDescriptor(src,String(i));
      if (stem === "property-abrupt-completion" && !i) assert.equal(typeof d?.get,"function",path);
      else {
        assert.equal(d?.value,p.xs[i],path);
        if (stem === "new-instance-from-sparse-array" || p.like)
          assert.equal(!!d,p.xs[i] !== undefined,path);
      }
    }
    actual[0] = watched(state,src,"source");
    if (p.map) actual[1] = new Proxy(args[1],{
      apply(mapper,receiver,xs) {
        assert.equal(receiver,p.explicit ? ctx.thisArg : undefined,path);
        assert.deepEqual(Array.from(xs),[p.xs[mapped],mapped],path);
        state.log.push("mapper");
        mapped++;
        if (p.answer) return mappedValue(ctx,info,p,state,mapped-1,mapper,receiver,xs);
        const out = capture(state,() => Reflect.apply(mapper,receiver,xs));
        assert.equal(out,xs[0]*(big ? 2n : 2),path);
        return out;
      }
    });
  } else assert.deepEqual(Array.from(args),p.xs,path);
  const ctor = new Proxy(self,{
    construct(construct,xs,newTarget) {
      assert.equal(newTarget,ctor,path);
      assert.deepEqual(Array.from(xs),[size],path);
      state.log.push("construct");
      assert.equal(created,undefined,path);
      created = Reflect.construct(construct,xs,construct);
      assert.equal(Object.getPrototypeOf(created),C.prototype,path);
      assert.equal(created.constructor,C,path);
      assert.equal(created.length,size,path);
      for (let i=0; i<size; i++) assert.equal(created[i],big ? 0n : 0,path);
      return created;
    }
  });
  let result,thrown;
  try {
    result = Reflect.apply(fn,ctor,actual);
  } catch (error) {
    thrown = error;
  }
  assert.deepEqual(state.log,sequence(from,p),path);
  assert.ok(created,path);
  if (p.test || p.type) {
    assert.equal(thrown?.constructor,p.test ? ctx.Test262Error : ctx.TypeError,path);
    if (p.test) assert.equal(thrown,state.error,path);
    for (let i=0; i<size; i++) assert.equal(created[i],big ? 0n : 0,path);
    throw thrown;
  }
  assert.equal(thrown,undefined,path);
  assert.equal(result,created,path);
  const floating = C.name.startsWith("Float");
  const column = p.xs.map(x => {
    if (p.answer) x = p.answer(x);
    else if (p.map) return x * (big ? 2n : 2);
    if (x === undefined || Number.isNaN(x)) return floating ? NaN : 0;
    if ((!floating && x === 0) || x === null) return 0;
    return x;
  });
  assert.deepEqual(Array.from(result),column,path);
  return result;
}

// Keep the identity of the throwing object. The original mapper stores
// that reference in a variable checked after truncating the transfer.
function conversionFailure(ctx,info,C,fn,self,args,index) {
  const {path,method,big} = info;
  const from = method === "from", mapped = from && index === 0;
  const state = {path,log:[]};
  const zero = big ? 0n : 0, value = big ? 42n : 42;
  const fresh = [zero,zero,zero];
  const committed = [value,zero,zero];
  const src = from ? args[0] : args;
  const original = src[0], throwing = src[1];
  const actual = args.slice();
  const restore = [];
  let view;
  assert.equal(self,C,path);
  assert.equal(fn.name,method,path);
  assert.equal(args.length,from ? mapped ? 2 : 1 : 3,path);
  assert.equal(src.length,3,path);

  function traceValue(item,fails) {
    const old = Object.getOwnPropertyDescriptor(item,"valueOf");
    assert.equal(typeof old?.value,"function",path);
    const observed = new Proxy(old.value,{
      apply(cb,receiver,values) {
        assert.equal(receiver,item,path);
        assert.equal(values.length,0,path);
        assert.deepEqual(Array.from(view),fails ? committed : fresh,path);
        state.log.push(fails ? "throw" : "convert");
        const result = capture(state,() => Reflect.apply(cb,receiver,values));
        assert.equal(fails,false,path);
        assert.equal(result,value,path);
        return result;
      }
    });
    Object.defineProperty(item,"valueOf",{...old,value:observed});
    restore.push(() => Object.defineProperty(item,"valueOf",old));
  }

  if (from) {
    assert.ok(Array.isArray(src),path);
    assert.equal(original,value,path);
    assert.equal(src[2],big ? 1n : 1,path);
    actual[0] = watched(state,src,"source");
  } else {
    assert.equal(original,src[2],path);
    assert.notEqual(original,throwing,path);
    traceValue(original,false);
  }
  traceValue(throwing,true);
  let visits = 0;
  if (mapped) actual[1] = new Proxy(args[1],{
    apply(map,receiver,pair) {
      const i = visits++;
      state.log.push("mapper");
      assert.equal(receiver,undefined,path);
      assert.equal(pair.length,2,path);
      assert.equal(pair[0],src[i],path);
      assert.equal(pair[1],i,path);
      assert.deepEqual(Array.from(view),i ? committed : fresh,path);
      const result = Reflect.apply(map,receiver,pair);
      assert.equal(result,src[i],path);
      return result;
    }
  });
  const ctor = new Proxy(C,{
    construct(typed,xs,newTarget) {
      assert.equal(newTarget,ctor,path);
      assert.equal(view,undefined,path);
      assert.deepEqual(Array.from(xs),[3],path);
      state.log.push("construct");
      view = Reflect.construct(typed,xs,typed);
      assert.equal(Object.getPrototypeOf(view),C.prototype,path);
      assert.deepEqual(Array.from(view),fresh,path);
      return view;
    }
  });
  let error;
  try {
    Reflect.apply(fn,ctor,actual);
  } catch (thrown) {
    error = thrown;
  } finally {
    for (const reset of restore) reset();
  }
  const expected = sequence(from,{xs:src});
  if (mapped) expected.push("mapper","mapper");
  if (!from) expected.push("convert");
  expected.push("throw");
  assert.deepEqual(state.log,expected,path);
  assert.equal(error?.constructor,ctx.Test262Error,path);
  assert.equal(error,state.error,path);
  assert.deepEqual(Array.from(view),committed,path);
  throw error;
}

function observeValues(ctx,info) {
  const {path,method,big,split} = info;
  const all = factoryRoster(ctx,big,!split);
  const groups = split ? [all.filter(x => x.ctor.name.startsWith("Float")),
    all.filter(x => !x.ctor.name.startsWith("Float"))] : [all];
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  let index = 0, current, count = 0;
  const perView = info.failure && method === "from" ? 2 : 1;
  ctx.TypedArray[method] = new Proxy(ctx.TypedArray[method],{
    apply(fn,self,args) {
      assert.ok(count < perView,path);
      const visit = count++;
      if (info.failure) return conversionFailure(ctx,info,current,fn,self,args,visit);
      return valuesCall(ctx,info,current,fn,self,args);
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      const i = index++;
      const roster = groups[i];
      assert.ok(roster,path);
      assert.equal(args.length,split ? 2 : 3,path);
      if (split) {
        assert.equal(args[1],i ? ctx.intArrayConstructors : ctx.floatArrayConstructors,path);
        assert.deepEqual(Array.from(args[1]),Array.from(new Set(roster.map(x => x.ctor))),path);
      } else {
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      }
      let visits = 0;
      const callback = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const item = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],item.ctor,path);
          assert.equal(pair[1].name,item.name,path);
          current = item.ctor;
          count = 0;
          const value = Reflect.apply(body,receiver,pair);
          assert.equal(count,perView,path);
          current = undefined;
          return value;
        }
      });
      const value = Reflect.apply(fn,self,[callback,...args.slice(1)]);
      assert.equal(visits,roster.length,path);
      return value;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(index,groups.length,path);
  };
}

// Preserve both the returned destination and its contents across repeated
// calls. The observed constructor result is the actual selected view.
function customCall(ctx,info,state,fn,self,args) {
  const {path,method,big,short} = info;
  const from = method === "from", i = state.calls++;
  const capacity = short ? 1 : from && i < 2 ? 2 : 3;
  const like = from && (i & 1) === 1;
  const sourceLength = !from && !short && !i ? 3 : 2;
  const convert = x => big ? BigInt(x) : x;
  const xs = like ? big && !short ? [0n,0n] : [undefined,undefined] :
    [1,2,3].slice(0,sourceLength).map(convert);
  const actual = args.slice();
  assert.equal(fn.name,method,path);
  assert.equal(typeof self,"function",path);
  if (!i) state.original = self;
  assert.equal(self,state.original,path);
  state.log = [];
  if (from) {
    assert.equal(args.length,1,path);
    const src = args[0];
    assert.equal(Array.isArray(src),!like,path);
    assert.equal(src.length,2,path);
    for (let k=0; k<2; ++k) {
      const d = Object.getOwnPropertyDescriptor(src,String(k));
      assert.equal(!!d,xs[k] !== undefined,path);
      assert.equal(d?.value,xs[k],path);
    }
    actual[0] = watched(state,src,"source");
  } else assert.deepEqual(Array.from(args),xs,path);

  let invoked = 0;
  const selected = new Proxy(self,{
    construct(original,values,newTarget) {
      assert.equal(invoked++,0,path);
      assert.equal(newTarget,selected,path);
      assert.deepEqual(Array.from(values),[sourceLength],path);
      state.log.push("construct");
      state.constructing = true;
      const x = Reflect.construct(original,values,original);
      state.constructing = false;
      assert.equal(x,state.view,path);
      assert.equal(x.length,capacity,path);
      assert.equal(state.allocations,short ? i+1 : from && i >= 2 ? 2 : 1,path);
      assert.deepEqual(Array.from(x),state.expected,path);
      return x;
    }
  });
  let result, thrown;
  try {
    result = Reflect.apply(fn,selected,actual);
  } catch (error) {
    thrown = error;
  }
  assert.equal(invoked,1,path);
  const order = sequence(from,{xs,like});
  if (short) order.length = order.indexOf("construct")+1;
  assert.deepEqual(state.log,order,path);
  if (short) {
    assert.equal(thrown?.constructor,ctx.TypeError,path);
    assert.equal(state.constructing,false,path);
    assert.deepEqual(Array.from(state.view),state.expected,path);
    throw thrown;
  }
  assert.equal(thrown,undefined,path);
  assert.equal(result,state.view,path);
  const floating = state.C.name.startsWith("Float");
  xs.forEach((x,k) => state.expected[k] = x === undefined ? floating ? NaN : 0 : x);
  assert.deepEqual(Array.from(result),state.expected,path);
  return result;
}

function customInputs(info,state,factory) {
  const {path,method,short,big} = info;
  const zero = big ? 0n : 0;
  const fake = new Proxy(state.C,{
    construct(C,args,newTarget) {
      assert.equal(state.constructing,short,path);
      assert.equal(newTarget,fake,path);
      assert.equal(args.length,1,path);
      assert.ok(state.request,path);
      assert.equal(args[0],state.request.input,path);
      const result = Reflect.construct(C,args,C);
      assert.equal(result.length,state.request.length,path);
      assert.equal(Object.getPrototypeOf(result),C.prototype,path);
      if (state.view) {
        assert.notEqual(state.view,result,path);
        assert.notEqual(state.view.buffer,result.buffer,path);
      }
      state.expected = Array(result.length).fill(zero);
      assert.deepEqual(Array.from(result),state.expected,path);
      state.view = result;
      state.allocations++;
      state.request = undefined;
      return result;
    }
  });
  const make = new Proxy(factory,{
    apply(fn,self,args) {
      assert.equal(state.constructing,short,path);
      assert.equal(state.request,undefined,path);
      const length = short ? 1 : method === "from" && !state.allocations ? 2 : 3;
      assert.deepEqual(Array.from(args),[length],path);
      const input = Reflect.apply(fn,self,args);
      state.request = {input,length};
      return input;
    }
  });
  return [fake,make];
}

function observeCustom(ctx,info) {
  const {path,method,big,short} = info;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big,false,!short);
  let current, visits = 0, calls = 0;
  ctx.TypedArray[method] = new Proxy(ctx.TypedArray[method],{
    apply(fn,self,args) { return customCall(ctx,info,current,fn,self,args); }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,short ? 1 : 4,path);
      if (!short) {
        assert.equal(args[1],null,path);
        assert.equal(args[2],null,path);
        assert.deepEqual(Array.from(args[3]),["immutable"],path);
      }
      const callback = new Proxy(args[0],{
        apply(call,receiver,pair) {
          const row = roster[visits++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          current = {C:row.ctor,allocations:0,constructing:false,calls:0,path};
          const result = Reflect.apply(call,receiver,customInputs(info,current,pair[1]));
          assert.equal(current.calls,(short ? 1 : 2)*(method === "from" ? 2 : 1),path);
          assert.equal(current.allocations,method === "from" ? 2 : 1,path);
          assert.equal(current.request,undefined,path);
          current = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,[callback,...args.slice(1)]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,visits],[1,roster.length],path);
  };
}

export function typedStaticPlan(row,source,harness,profile) {
  typedStaticMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = plan(path);
  if (profile === "typedStaticCustom") return ctx => observeCustom(ctx,info);
  if (profile === "typedStaticValues" || info.failure || info.mode !== undefined) return ctx => observeValues(ctx,info);
  const {inside,big,mapper,method} = info;
  return ctx => {
    const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
    const roster = inside ? factoryRoster(ctx,big,true) : [];
    const calls = mapper ? 7 : 1;
    let callbacks = 0, visits = 0, current = inside ? undefined : {ctor:ctx.TypedArray,count:0};
    ctx.TypedArray[method] = new Proxy(ctx.TypedArray[method],{
      apply(fn,self,args) {
        assert.ok(current,path);
        return observeCall(ctx,info,current,fn,self,args);
      }
    });
    if (inside) ctx[helper] = new Proxy(ctx[helper],{
      apply(fn,self,args) {
        assert.equal(callbacks++,0,path);
        assert.equal(args.length,3,path);
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
        const callback = new Proxy(args[0],{
          apply(body,receiver,pair) {
            const item = roster[visits++];
            assert.equal(pair.length,2,path);
            assert.equal(pair[0],item.ctor,path);
            assert.equal(pair[1].name,item.name,path);
            current = {ctor:item.ctor,count:0};
            const value = Reflect.apply(body,receiver,pair);
            assert.equal(current.count,calls,path);
            current = undefined;
            return value;
          }
        });
        return Reflect.apply(fn,self,[callback,...args.slice(1)]);
      }
    });
    return completion => {
      assert.equal(completion,undefined,path);
      if (inside) assert.deepEqual([callbacks,visits],[1,roster.length],path);
      else assert.equal(current.count,calls,path);
      if (mapper) assert.equal(ctx.getIterator,0,path);
    };
  };
}
