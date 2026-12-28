import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

// The inventory path selects the independent runtime checks. The Lean
// reader still consumes the complete source. Run these hooks only in
// a fresh realm after the same script finished without instrumentation.
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);
const prefix = /^test\/built-ins\/TypedArray\/prototype\/(map|filter|slice|subarray)\/(BigInt\/)?speciesctor-get-([\w-]+)\.js$/;
const destination = /^test\/built-ins\/TypedArray\/prototype\/(map|filter|slice)\/(BigInt\/)?speciesctor-(destination-resizable)\.js$/;
const parts = path => prefix.exec(path) ?? destination.exec(path);
const resizeProfile = profile => profile === "typedSpeciesResize" || profile === "typedSpeciesDestination";
const gate = new Set([
  "ctor-abrupt","ctor-returns-throws","species-abrupt","species-returns-throws",
  "species-custom-ctor-throws","species-custom-ctor-length-throws",
]);

export function speciesProfile(path) {
  const [,method,,name] = parts(path) ?? [];
  if (destination.test(path)) return "typedSpeciesDestination";
  if (method !== "subarray" && name === "species-custom-ctor-length-throws-resizable-arraybuffer")
    return "typedSpeciesResize";
  if (method === "subarray" && name === "species-custom-ctor-invocation") return "typedSpeciesRegionArgs";
  if (method !== "subarray" && ["species-custom-ctor-invocation","species-custom-ctor-length"].includes(name))
    return "typedSpeciesCount";
  if (["species-custom-ctor","species-custom-ctor-returns-another-instance"].includes(name))
    return "typedSpeciesIdentity";
  if (name === "ctor-inherited") return "typedSpeciesInherited";
  if (["ctor","species","species-use-default-ctor"].includes(name)) return "typedSpeciesDefault";
  if (gate.has(name) && !(method === "subarray" && name === "species-custom-ctor-length-throws"))
    return "typedSpeciesGate";
}

export function speciesMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === speciesProfile(path),path);
  const [,,group,name] = parts(path);
  const symbols = name.startsWith("species") || profile === "typedSpeciesDestination" ? ["Symbol.species"] :
    name === "ctor-returns-throws" ? ["Symbol"] : [];
  const features = [...(group ? ["BigInt"] : []),...symbols,"TypedArray"];
  if (resizeProfile(profile)) features.push("resizable-arraybuffer");
  const includes = profile === "typedSpeciesRegionArgs" ?
    ["compareArray.js","testTypedArray.js"] : profile === "typedSpeciesIdentity" ?
      ["testTypedArray.js","compareArray.js"] : ["testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],path);
}

function planGate(ctx,{path,name,method,big}) {
  const convert = big ? BigInt : Number;
  const constructorKey = name.startsWith("ctor-");
  const dual = name === "destination-resizable";
  const initial = (constructorKey ? [40,41,42,43] : [0,0]).map(convert);
  const source = ctor => dual ? Array(8 / ctor.BYTES_PER_ELEMENT).fill(convert(0)) : initial;
  const wantsCallback = method === "filter" || method === "map";
  const getter = name.endsWith("-abrupt");
  const custom = dual || name.startsWith("species-custom-");
  const resized = dual || name === "species-custom-ctor-length-throws-resizable-arraybuffer";
  const short = resized || name === "species-custom-ctor-length-throws";
  const invalid = name.endsWith("-returns-throws");
  const errorClass = getter ? ctx.Test262Error : ctx.TypeError;
  const expectedCalls = invalid ? 6 : 1;
  const counted = name === "ctor-abrupt" && method === "map";
  const key = constructorKey ? "constructor" : ctx.Symbol.species;
  const output = (method === "filter" && !["species-returns-throws","species-custom-ctor-throws"].includes(name))
    ? true : undefined;

  function inspectInvalid(value,index) {
    if (constructorKey && index === 5) {
      assert.equal(typeof value,"symbol",path);
      assert.equal(value.description,"1",path);
    } else if (!constructorKey && index === 2) {
      assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(value),[],path);
    } else {
      const expected = constructorKey ? [42,"1",null,NaN,false] : [0,"string",null,NaN,false,true];
      assert.equal(value,expected[index],path);
    }
  }

  // The observer takes the descriptor, never invokes the getter itself.
  // Only the custom constructor's data descriptor changes temporarily.
  function watchConstruction(holder,descriptor,self,invocation) {
    const ctor = descriptor.value;
    const values = source(invocation.ctor);
    assert.equal(typeof ctor,"function",path);
    if (!short && wantsCallback) assert.equal(ctor,ctx.Array,path);
    else assert.equal(Object.getPrototypeOf(ctor),ctx.Function.prototype,path);
    const wrapper = new Proxy(ctor,{
      construct(fn,args,newTarget) {
        assert.equal(newTarget,wrapper,path);
        // The pinned V8 passes a third undefined on auto-length views.
        // ECMA-262 23.2.3.30 passes only buffer and offset. The constructor
        // in these two rejection scripts is empty. TypedSpecies.auto_subarray
        // proves that the different lists produce the same result and heap.
        // Never reuse this comparison for code that examines arguments.
        const tracked = method === "subarray" && self.buffer.resizable;
        if (tracked) {
          assert.equal(name,"species-custom-ctor-throws",path);
          assert.equal(ctor.length,0,path);
          assert.match(ctx.Function.prototype.toString.call(ctor),/^function\s*\(\s*\)\s*\{\s*\}$/);
        }
        const expected = method === "subarray"
          ? [self.buffer,0,tracked ? undefined : values.length]
          : [method === "filter" && !output ? 0 : values.length];
        assert.equal(args.length,expected.length,path);
        for (let i = 0; i < args.length; i++) assert.equal(args[i],expected[i],path);
        invocation.events.push("construct");
        const result = Reflect.construct(fn,args,newTarget);
        if (short) {
          assert.equal(Object.getPrototypeOf(result),invocation.ctor.prototype,path);
          if (resized) assert.equal(result,invocation.tracking,path);
          assert.equal(result.length,0,path);
          assert.equal(result.buffer.byteLength,0,path);
          assert.notEqual(result.buffer,self.buffer,path);
        } else if (wantsCallback) {
          assert.ok(Array.isArray(result),path);
          assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
          assert.equal(result.length,expected[0],path);
        } else {
          assert.equal(Object.getPrototypeOf(result),fn.prototype,path);
          assert.ok(!ArrayBuffer.isView(result),path);
        }
        invocation.events.push("return");
        return result;
      },
    });
    Object.defineProperty(holder,key,{...descriptor,value:wrapper});
    return () => Object.defineProperty(holder,key,descriptor);
  }

  function install(visit) {
    ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
      apply(fn,self,args) {
        const g = visit();
        assert.ok(getter && g && !g.defined,path);
        assert.equal(args.length,3,path);
        const [holder,property,fields] = args;
        assert.equal(property,key,path);
        assert.deepEqual(Reflect.ownKeys(fields),["get"],path);
        const get = new Proxy(fields.get,{
          apply(cb,receiver,params) {
            assert.equal(receiver,holder,path);
            assert.equal(params.length,0,path);
            const now = g.current;
            assert.ok(now && !now.thrown,path);
            now.events.push("getter");
            try { Reflect.apply(cb,receiver,params); }
            catch (error) {
              assert.equal(Object.getPrototypeOf(error),ctx.Test262Error.prototype,path);
              now.thrown = error;
              throw error;
            }
            assert.fail(path);
          },
        });
        g.defined = {holder,get};
        return Reflect.apply(fn,self,[holder,property,{get}]);
      },
    });
    ctx.assert.throws = new Proxy(ctx.assert.throws,{
      apply(fn,self,args) {
        const g = visit();
        assert.ok(g && !g.current && g.attempts < expectedCalls,path);
        assert.equal(args[0],errorClass,path);
        if (resized) assert.ok(g.shrunk && g.tracking,path);
        const now = g.current = {ctor:g.ctor,tracking:g.tracking,events:[]};
        const out = Reflect.apply(fn,self,args);
        assert.equal(out,undefined,path);
        assert.ok(now.error,path);
        const expected = ["method"];
        if (method === "filter") for (const _ of source(g.ctor)) expected.push("callback");
        if (getter) expected.push("getter");
        if (custom) expected.push("construct","return");
        expected.push("throw");
        assert.deepEqual(now.events,expected,path);
        g.current = undefined;
        g.attempts++;
        return out;
      },
    });
    if (counted) ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
      apply(fn,self,args) {
        const g = visit();
        assert.ok(g && !g.current && g.attempts === 1,path);
        assert.deepEqual(Array.from(args).slice(0,2),[0,0],path);
        g.countChecks++;
        return Reflect.apply(fn,self,args);
      },
    });
    const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
    proto[method] = new Proxy(proto[method],{
      apply(fn,self,args) {
        const g = visit(), now = g.current;
        const values = source(g.ctor);
        assert.ok(now && !now.events.length,path);
        now.events.push("method");
        if (g.receiver === undefined) g.receiver = self;
        assert.equal(self,g.receiver,path);
        assert.equal(Object.getPrototypeOf(self),g.ctor.prototype,path);
        assert.equal(!!self.buffer.resizable,g.resizable,path);
        assert.deepEqual(Array.from(self),values,path);
        const holder = constructorKey ? self : Object.getOwnPropertyDescriptor(self,"constructor").value;
        if (!constructorKey) assert.equal(Object.getPrototypeOf(holder),ctx.Object.prototype,path);
        const descriptor = Object.getOwnPropertyDescriptor(holder,key);
        if (getter) {
          assert.equal(g.defined.holder,holder,path);
          assert.equal(descriptor.get,g.defined.get,path);
        } else {
          assert.deepEqual([descriptor.writable,descriptor.enumerable,descriptor.configurable],[true,true,true],path);
          if (invalid) inspectInvalid(descriptor.value,g.attempts);
        }
        if (resized && !dual && method === "filter") assert.equal(descriptor.value,g.beforeResize,path);
        const restore = custom ? watchConstruction(holder,descriptor,self,now) : undefined;
        if (wantsCallback) {
          assert.equal(args.length,1,path);
          let cursor = 0;
          args = [new Proxy(args[0],{
            apply(cb,receiver,params) {
              assert.equal(method,"filter",path);
              assert.equal(receiver,undefined,path);
              assert.equal(params.length,3,path);
              assert.equal(params[0],values[cursor],path);
              assert.equal(params[1],cursor++,path);
              assert.equal(params[2],self,path);
              const value = Reflect.apply(cb,receiver,params);
              assert.equal(value,output,path);
              now.events.push("callback");
              return value;
            },
          })];
        } else assert.deepEqual(Array.from(args),method === "slice" ? [] : [0],path);
        try { Reflect.apply(fn,self,args); }
        catch (error) {
          assert.equal(Object.getPrototypeOf(error),errorClass.prototype,path);
          if (getter) assert.equal(error,now.thrown,path);
          assert.deepEqual(Array.from(self),values,path);
          now.error = error;
          now.events.push("throw");
          throw error;
        } finally { restore?.(); }
        assert.fail(path);
      },
    });
  }

  return {
    install,
    input(value) {
      const values = initial;
      if (constructorKey) {
        assert.ok(Array.isArray(value),path);
        assert.deepEqual(Array.from(value),values,path);
      } else assert.equal(value,values.length,path);
    },
    finish(g) {
      assert.equal(g.attempts,expectedCalls,path);
      assert.equal(g.countChecks,counted ? 1 : 0,path);
      assert.equal(!!g.defined,getter,path);
      assert.equal(g.current,undefined,path);
    },
  };
}

// This observer never invokes a getter to inspect it. In the inherited
// case only the original source's two subsequent result.constructor
// reads may enter the getter again.
function planDefault(ctx,{path,name,method,big}) {
  const inherited = name === "ctor-inherited";
  const own = name === "ctor" || inherited;
  const missing = name === "species-use-default-ctor";
  const observed = name !== "species";
  const values = (own ? [40,41,42,43] : [0,0]).map(big ? BigInt : Number);
  const wanted = missing ? [] : [1];
  const calls = missing ? 2 : 1;
  const callbackResult = method === "filter" ? (own ? true : undefined)
    : big ? 0n : own ? 0 : undefined;
  function install(visit) {
    ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
      apply(fn,self,args) {
        const g = visit();
        assert.ok(g && !missing && !g.defined,path);
        assert.equal(args.length,3,path);
        const [holder,key,fields] = args;
        assert.equal(key,own ? "constructor" : ctx.Symbol.species,path);
        assert.deepEqual(Reflect.ownKeys(fields),["get"],path);
        if (inherited) assert.equal(holder,g.ctor.prototype,path);
        const get = new Proxy(fields.get,{
          apply(cb,receiver,params) {
            assert.equal(params.length,0,path);
            if (g.events) {
              assert.equal(receiver,own ? g.receiver : holder,path);
              g.events.push("getter");
            } else {
              assert.ok(inherited && g.result && receiver === g.result,path);
              g.later++;
            }
            const v = Reflect.apply(cb,receiver,params);
            assert.equal(v,undefined,path);
            return v;
          },
        });
        g.defined = {holder,get};
        return Reflect.apply(fn,self,[holder,key,{get}]);
      },
    });
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
      apply(fn,self,args) {
        const g = visit();
        assert.ok(g && !g.events && g.result,path);
        const expected = g.assertions.shift();
        assert.ok(expected,path);
        assert.equal(args[0],expected[0],path);
        assert.equal(args[1],expected[0],path);
        if (expected.length > 1) assert.equal(g.later,expected[1],path);
        return Reflect.apply(fn,self,args);
      },
    });
    const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
    proto[method] = new Proxy(proto[method],{
      apply(fn,self,args) {
        const g = visit();
        assert.ok(g && !g.events && g.attempts < calls,path);
        assert.equal(g.assertions?.length ?? 0,0,path);
        assert.equal(Object.getPrototypeOf(self),g.ctor.prototype,path);
        assert.equal(!!self.buffer.resizable,g.resizable,path);
        assert.deepEqual(Array.from(self),values,path);
        if (g.receiver === undefined) g.receiver = self;
        assert.equal(g.receiver,self,path);
        const holder = own ? (inherited ? g.ctor.prototype : self)
          : Object.getOwnPropertyDescriptor(self,"constructor").value;
        const descriptor = Object.getOwnPropertyDescriptor(holder,own ? "constructor" : ctx.Symbol.species);
        if (missing) {
          if (g.attempts === 0) assert.equal(descriptor,undefined,path);
          else assert.equal(descriptor.value,null,path);
        } else {
          assert.equal(g.defined.holder,holder,path);
          assert.equal(descriptor.get,g.defined.get,path);
          assert.equal(descriptor.configurable,inherited,path);
          assert.equal(descriptor.enumerable,false,path);
          assert.equal(descriptor.set,undefined,path);
        }
        const expected = [];
        if (!missing && method !== "filter") expected.push("getter");
        g.events = [];
        if (method === "map" || method === "filter") {
          assert.equal(args.length,1,path);
          let i = 0;
          for (const _ of values) expected.push("callback");
          args = [new Proxy(args[0],{
            apply(cb,receiver,params) {
              assert.equal(receiver,undefined,path);
              assert.equal(params.length,3,path);
              assert.equal(params[0],values[i],path);
              assert.equal(params[1],i++,path);
              assert.equal(params[2],self,path);
              const result = Reflect.apply(cb,receiver,params);
              assert.equal(result,callbackResult,path);
              g.events.push("callback");
              return result;
            },
          })];
        } else assert.deepEqual(Array.from(args),method === "slice" ? [] : [0],path);
        if (!missing && method === "filter") expected.push("getter");
        const out = Reflect.apply(fn,self,args);
        assert.deepEqual(g.events,expected,path);
        g.events = undefined;
        assert.notEqual(out,self,path);
        assert.notEqual(out,g.result,path);
        assert.equal(Object.getPrototypeOf(out),g.ctor.prototype,path);
        assert.equal(out.buffer === self.buffer,method === "subarray",path);
        assert.equal(out.byteOffset,0,path);
        const resultValues = method === "filter" && !callbackResult ? []
          : method === "map" ? values.map(() => big ? 0n :
              callbackResult === undefined && g.ctor.name.startsWith("Float") ? NaN : 0)
          : values;
        assert.deepEqual(Array.from(out),resultValues,path);
        assert.deepEqual(Array.from(self),values,path);
        g.result = out;
        g.attempts++;
        g.assertions = wanted.map(value => [value,0]);
        if (observed) g.assertions.push([g.ctor.prototype,0],[inherited ? undefined : g.ctor,inherited ? 1 : 0]);
        if (inherited) g.assertions.push([7,2]);
        return out;
      },
    });
  }
  return {
    install,
    input(value) {
      if (own) assert.deepEqual(Array.from(value),values,path);
      else assert.equal(value,values.length,path);
    },
    finish(g) {
      assert.equal(g.attempts,calls,path);
      assert.equal(g.assertions.length,0,path);
      assert.equal(g.later,inherited ? 2 : 0,path);
      assert.equal(!!g.defined,!missing,path);
    },
  };
}

// Track the first argument, index and receiver for each callback
// together with its return value. The helper is shared by custom
// species profiles whose callback bodies ignore this.
function callbackProbe(path,sample,input,args,events,answer) {
  assert.equal(args.length,1,path);
  let index = 0;
  return [new Proxy(args[0],{
    apply(fn,self,values) {
      assert.equal(self,undefined,path);
      assert.equal(values.length,3,path);
      assert.equal(values[0],input[index],path);
      assert.equal(values[1],index++,path);
      assert.equal(values[2],sample,path);
      events.push("callback");
      const out = Reflect.apply(fn,self,values);
      assert.equal(out,answer(values[0]),path);
      return out;
    },
  })];
}

function installedCtor(ctx,path,self) {
  const holder = Object.getOwnPropertyDescriptor(self,"constructor").value;
  assert.equal(Object.getPrototypeOf(holder),ctx.Object.prototype,path);
  const desc = Object.getOwnPropertyDescriptor(holder,ctx.Symbol.species);
  assert.deepEqual([desc.writable,desc.enumerable,desc.configurable],[true,true,true],path);
  assert.equal(Object.getPrototypeOf(desc.value),ctx.Function.prototype,path);
  return [holder,desc.value];
}

function planIdentity(ctx,{path,big,method,name}) {
  const fresh = name === "species-custom-ctor";
  const convert = big ? BigInt : Number;
  const data = method === "map" || method === "filter";
  const sharing = method === "subarray";
  const values = (fresh ? [40,41,42] : [40]).map(convert);
  const previous = [1,0,1].map(convert);
  const answer = value => method === "map" ? value + convert(7) : fresh ? true : undefined;
  const wanted = data ? (method === "map" ? values.map(answer) : values.filter(answer)) :
    fresh ? values.slice(1) : [];
  const final = fresh ? wanted : wanted.concat(previous.slice(wanted.length));
  const base = big ? ctx.BigInt64Array : ctx.Int8Array;
  const alternate = big ? ctx.BigUint64Array : ctx.Int16Array;

  function install(visit) {
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
      apply(fn,self,args) {
        const g = visit();
        assert.ok(g.checks?.length,path);
        const expected = g.checks.shift();
        assert.equal(args[0],expected,path);
        assert.equal(args[1],expected,path);
        return Reflect.apply(fn,self,args);
      },
    });
    ctx.compareArray = new Proxy(ctx.compareArray,{
      apply(fn,self,args) {
        const g = visit();
        assert.ok(g.out && !g.compared,path);
        assert.equal(g.checks.length,0,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],g.out,path);
        assert.ok(Array.isArray(args[1]),path);
        assert.deepEqual(Array.from(g.out),final,path);
        assert.deepEqual(Array.from(args[1]),final,path);
        const ok = Reflect.apply(fn,self,args);
        assert.equal(ok,true,path);
        g.compared = true;
        return ok;
      },
    });
    const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
    proto[method] = new Proxy(proto[method],{
      apply(fn,self,args) {
        const g = visit();
        assert.equal(g.attempts++,0,path);
        assert.equal(Object.getPrototypeOf(self),g.ctor.prototype,path);
        assert.equal(!!self.buffer.resizable,g.resizable,path);
        assert.deepEqual(Array.from(self),values,path);
        const [holder,construct] = installedCtor(ctx,path,self);
        const events = [], order = [];
        if (data) {
          args = callbackProbe(path,self,values,args,events,answer);
          for (const _ of values) order.push("callback");
        } else assert.deepEqual(Array.from(args),fresh ? [1] : [0,0],path);
        if (method === "filter") order.push("construct");
        else order.unshift("construct");
        const wrapper = new Proxy(construct,{
          construct(target,params,newTarget) {
            assert.equal(newTarget,wrapper,path);
            assert.equal(g.out,undefined,path);
            if (sharing) {
              assert.equal(params[0],self.buffer,path);
              assert.equal(params[1],fresh ? g.ctor.BYTES_PER_ELEMENT : 0,path);
              if (fresh && g.resizable) {
                // Sharing.forwarded proves the same formals with either
                // list. Only accept this closure that never reads arguments.
                const text = ctx.Function.prototype.toString.call(target);
                assert.match(text,/^function\s*\(\s*buffer\s*,\s*offset\s*,\s*length\s*\)\s*\{\s*calls\+\+;\s*return new TA\(buffer,\s*offset,\s*length\);\s*\}$/);
                assert.ok(params.length === 2 || params.length === 3,path);
                assert.equal(params[2],undefined,path);
              } else {
                assert.equal(params.length,3,path);
                assert.equal(params[2],wanted.length,path);
              }
            } else assert.deepEqual(Array.from(params),[wanted.length],path);
            events.push("construct");
            const out = Reflect.construct(target,params,target);
            const ctor = fresh ? g.ctor : data && g.ctor === base ? alternate : base;
            assert.notEqual(out,self,path);
            assert.equal(Object.getPrototypeOf(out),ctor.prototype,path);
            assert.equal(out.buffer === self.buffer,fresh && sharing,path);
            assert.equal(out.byteOffset,fresh && sharing ? g.ctor.BYTES_PER_ELEMENT : 0,path);
            const initial = fresh ? (sharing ? final : Array(final.length).fill(convert(0))) : previous;
            assert.deepEqual(Array.from(out),initial,path);
            g.out = out;
            return out;
          },
        });
        holder[ctx.Symbol.species] = wrapper;
        const result = Reflect.apply(fn,self,args);
        assert.deepEqual(events,order,path);
        assert.equal(result,g.out,path);
        assert.deepEqual(Array.from(result),final,path);
        assert.deepEqual(Array.from(self),values,path);
        g.checks = fresh ? (data ? [1,result] : [1]) : [result];
        return result;
      },
    });
  }

  return {
    install,
    input(value) { assert.deepEqual(Array.from(value),values,path); },
    finish(g) {
      assert.equal(g.attempts,1,path);
      assert.equal(g.compared,true,path);
    },
  };
}

function planCount(ctx,{path,big,method,name}) {
  const convert = big ? BigInt : Number;
  const capture = name === "species-custom-ctor-invocation";
  const values = (capture ? (method === "slice" ? [40,41,42] : [40,42,42]) : [0,0]).map(convert);
  const answer = x => capture ? x === convert(42) : method === "filter" ? true : convert(0);
  const output = method === "map" ? values.map(x => convert(Number(answer(x)))) :
    method === "filter" ? values.filter(answer) : values.slice(capture ? 1 : 0);
  const sizes = capture ? [output.length] : [2,5];

  function install(visit) {
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
      apply(fn,self,args) {
        const g = visit();
        assert.ok(g.waiting?.length,path);
        const expected = g.waiting.shift();
        assert.equal(args[0],expected,path);
        assert.equal(args[1],expected,path);
        return Reflect.apply(fn,self,args);
      },
    });
    const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
    proto[method] = new Proxy(proto[method],{
      apply(fn,self,args) {
        const g = visit();
        assert.equal(g.waiting?.length ?? 0,0,path);
        assert.ok(g.attempts < sizes.length,path);
        const size = sizes[g.attempts];
        if (!g.receiver) g.receiver = self;
        assert.equal(self,g.receiver,path);
        assert.equal(Object.getPrototypeOf(self),g.ctor.prototype,path);
        assert.equal(!!self.buffer.resizable,g.resizable,path);
        assert.deepEqual(Array.from(self),values,path);
        const [holder,construct] = installedCtor(ctx,path,self);
        if (g.attempts === 0) g.original = construct;
        assert.equal(g.original,construct,path);
        const events = [], wanted = [];
        if (method === "slice") assert.deepEqual(Array.from(args),capture ? [1] : [],path);
        else {
          args = callbackProbe(path,self,values,args,events,answer);
          for (const _ of values) wanted.push("callback");
        }
        if (method === "filter") wanted.push("construct");
        else wanted.unshift("construct");
        let allocated;
        const wrapped = new Proxy(construct,{
          construct(target,params,newTarget) {
            assert.equal(newTarget,wrapped,path);
            assert.equal(allocated,undefined,path);
            assert.deepEqual(Array.from(params),[output.length],path);
            events.push("construct");
            allocated = Reflect.construct(target,params,target);
            assert.notEqual(allocated,g.last,path);
            assert.equal(Object.getPrototypeOf(allocated),g.ctor.prototype,path);
            assert.notEqual(allocated.buffer,self.buffer,path);
            assert.deepEqual(Array.from(allocated),Array(size).fill(convert(0)),path);
            return allocated;
          },
          get(target,key,receiver) {
            if (key !== ctx.Symbol.hasInstance) return Reflect.get(target,key,receiver);
            const intrinsic = Reflect.get(target,key);
            return candidate => {
              assert.ok(capture && !g.instance && !g.waiting.length,path);
              assert.notEqual(candidate,allocated,path);
              assert.equal(Object.getPrototypeOf(candidate),target.prototype,path);
              g.instance = Reflect.apply(intrinsic,target,[candidate]);
              assert.equal(g.instance,true,path);
              return g.instance;
            };
          },
        });
        holder[ctx.Symbol.species] = wrapped;
        const result = Reflect.apply(fn,self,args);
        if (!capture) holder[ctx.Symbol.species] = construct;
        assert.equal(result,allocated,path);
        assert.deepEqual(events,wanted,path);
        assert.deepEqual(Array.from(self),values,path);
        assert.deepEqual(Array.from(result),output.concat(Array(size-output.length).fill(convert(0))),path);
        g.last = result;
        g.attempts++;
        g.waiting = capture ? [1,output.length] : [size];
        return result;
      },
    });
  }

  return {
    install,
    input(value) {
      if (capture) assert.deepEqual(Array.from(value),values,path);
      else assert.equal(value,values.length,path);
    },
    finish(g) {
      assert.equal(g.attempts,sizes.length,path);
      assert.equal(g.waiting.length,0,path);
      assert.equal(!!g.instance,capture,path);
    },
  };
}

// Direct construction with a separate tracking view. Observe the
// buffer before and after its actual resize and the position of the
// two ordinary constructor writes relative to that call.
function planResize(ctx,options) {
  const {path,method} = options;
  const dual = options.name === "destination-resizable";
  const gate = planGate(ctx,options);
  return {
    install(visit) {
      gate.install(visit);
      const p = ctx.ArrayBuffer.prototype;
      p.resize = new Proxy(p.resize,{
        apply(fn,buffer,args) {
          const g = visit();
          assert.ok(g.receiver && g.tracking && !g.shrunk && !g.current,path);
          assert.equal(buffer,g.tracking.buffer,path);
          assert.deepEqual(Array.from(args),[0],path);
          const holder = Object.getOwnPropertyDescriptor(g.receiver,"constructor");
          if (!dual && method === "filter") {
            g.beforeResize = Object.getOwnPropertyDescriptor(holder.value,ctx.Symbol.species).value;
            assert.equal(typeof g.beforeResize,"function",path);
          } else assert.equal(holder,undefined,path);
          const result = Reflect.apply(fn,buffer,args);
          assert.equal(result,undefined,path);
          assert.equal(buffer.byteLength,0,path);
          assert.equal(buffer.maxByteLength,20,path);
          assert.equal(g.tracking.length,0,path);
          assert.equal(g.tracking.buffer,buffer,path);
          assert.equal(g.receiver.length,dual ? 8 / g.ctor.BYTES_PER_ELEMENT : 2,path);
          g.shrunk = true;
          return result;
        },
      });
    },
    prepare(g) {
      const wrapped = new Proxy(g.ctor,{
        construct(ctor,args,newTarget) {
          assert.equal(newTarget,wrapped,path);
          assert.equal(args.length,1,path);
          const out = Reflect.construct(ctor,args,ctor);
          if (!g.receiver) {
            if (dual) {
              const buffer = args[0];
              assert.equal(Object.getPrototypeOf(buffer),ctx.ArrayBuffer.prototype,path);
              assert.equal(buffer.byteLength,8,path);
              assert.equal(buffer.maxByteLength,100,path);
              assert.equal(buffer.resizable,true,path);
              assert.equal(out.buffer,buffer,path);
              assert.equal(out.byteOffset,0,path);
              assert.equal(out.length,8 / ctor.BYTES_PER_ELEMENT,path);
              g.resizable = true;
            } else assert.equal(args[0],2,path);
            g.receiver = out;
          } else {
            assert.ok(!g.tracking,path);
            const buffer = args[0];
            assert.notEqual(buffer,g.receiver.buffer,path);
            assert.equal(Object.getPrototypeOf(buffer),ctx.ArrayBuffer.prototype,path);
            assert.equal(buffer.resizable,true,path);
            assert.equal(buffer.byteLength,10,path);
            assert.equal(buffer.maxByteLength,20,path);
            assert.equal(out.buffer,buffer,path);
            assert.equal(out.byteOffset,0,path);
            assert.equal(out.length,Math.floor(10 / ctor.BYTES_PER_ELEMENT),path);
            g.tracking = out;
          }
          return out;
        },
      });
      return wrapped;
    },
    finish(g) {
      assert.equal(g.shrunk,true,path);
      gate.finish(g);
    },
  };
}

// subarray(1) with an omitted end. The second run records the real
// argument list before the closure forwards its three formal parameters.
// Passing extra=true is an explicit diagnostic for a third undefined.
function planRegion(ctx,{path,big,extra}) {
  const values = [40,41,42].map(big ? BigInt : Number);
  const message = "Constructor called with arguments";
  function install(visit) {
    const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
    proto.subarray = new Proxy(proto.subarray,{
      apply(fn,self,args) {
        const g = visit();
        assert.equal(g.attempts++,0,path);
        assert.deepEqual(Array.from(args),[1],path);
        assert.equal(Object.getPrototypeOf(self),g.ctor.prototype,path);
        assert.deepEqual(Array.from(self),values,path);
        const buffer = self.buffer;
        assert.equal(buffer.resizable,g.resizable,path);
        const width = g.ctor.BYTES_PER_ELEMENT;
        assert.equal(self.byteOffset,0,path);
        assert.equal(buffer.byteLength,3*width,path);
        g.expected = g.resizable ? [buffer,width] : [buffer,width,2];
        g.mismatch = extra && g.resizable;
        g.actual = g.mismatch ? [...g.expected,undefined] : g.expected;
        g.events = [];
        const holder = Object.getOwnPropertyDescriptor(self,"constructor").value;
        const key = ctx.Symbol.species;
        const original = Object.getOwnPropertyDescriptor(holder,key).value;
        const wrapped = new Proxy(original,{
          construct(target,params,newTarget) {
            assert.equal(newTarget,wrapped,path);
            assert.equal(g.events.length,0,path);
            assert.equal(params[0],buffer,path);
            assert.deepEqual(Array.from(params),g.actual,path);
            g.events.push("construct");
            const out = Reflect.construct(target,params,target);
            assert.notEqual(out,self,path);
            assert.equal(Object.getPrototypeOf(out),g.ctor.prototype,path);
            assert.equal(out.buffer,buffer,path);
            assert.equal(out.byteOffset,width,path);
            assert.deepEqual(Array.from(out),values.slice(1),path);
            g.out = out;
            return out;
          },
          get(target,symbol,receiver) {
            if (symbol !== ctx.Symbol.hasInstance) return Reflect.get(target,symbol,receiver);
            const intrinsic = Reflect.get(target,symbol);
            return candidate => {
              assert.deepEqual(g.events,["construct","compare"],path);
              assert.notEqual(candidate,g.out,path);
              assert.equal(Object.getPrototypeOf(candidate),target.prototype,path);
              const passed = Reflect.apply(intrinsic,target,[candidate]);
              assert.equal(passed,true,path);
              g.events.push("instanceof");
              return passed;
            };
          },
        });
        holder[key] = wrapped;
        const out = Reflect.apply(fn,self,args);
        assert.deepEqual(g.events,["construct"],path);
        assert.equal(out,g.out,path);
        assert.deepEqual(Array.from(self),values,path);
        return out;
      },
    });
    ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
      apply(fn,self,args) {
        const g = visit();
        assert.deepEqual(g.events,["construct"],path);
        assert.equal(args.length,3,path);
        const [actual,expected,description] = args;
        assert.equal(description,message,path);
        assert.equal(Object.prototype.toString.call(actual),"[object Arguments]",path);
        assert.equal(Object.getOwnPropertyDescriptor(actual,"length").value,g.actual.length,path);
        assert.equal(actual[0],g.expected[0],path);
        assert.equal(expected[0],g.expected[0],path);
        assert.deepEqual(Array.from(actual),g.actual,path);
        assert.deepEqual(Array.from(expected),g.expected,path);
        g.events.push("compare");
        if (!g.mismatch) return Reflect.apply(fn,self,args);
        try { Reflect.apply(fn,self,args); }
        catch (e) {
          assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
          const width = g.ctor.BYTES_PER_ELEMENT;
          const body = "[[object ArrayBuffer], " + width;
          g.reason = "Actual " + body + ", undefined] and expected " + body +
            "] should have the same contents. " + message;
          assert.equal(e.message,g.reason,path);
          g.failure = e;
          throw e;
        }
        assert.fail(path);
      },
    });
  }
  return {
    install,
    input(value) { assert.deepEqual(Array.from(value),values,path); },
    finish(g) {
      assert.equal(g.attempts,1,path);
      assert.deepEqual(g.events,["construct","compare","instanceof"],path);
    },
  };
}

export function typedSpeciesPlan(row,source,harness,profile) {
  return installPlan(row,source,harness,profile,false);
}

export function typedSpeciesRegionPlan(row,source,harness,profile,extra = false) {
  assert.equal(profile,"typedSpeciesRegionArgs",row.path);
  assert.equal(typeof extra,"boolean",row.path);
  return installPlan(row,source,harness,profile,extra);
}

function installPlan(row,source,harness,profile,extra) {
  speciesMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  if (row.includes.includes("compareArray.js"))
    assert.equal(sha256(harness.get("compareArray.js")),"3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d",path);
  const [,method,group,name] = parts(path);
  const big = !!group;
  return ctx => {
    const direct = profile === "typedSpeciesInherited" || resizeProfile(profile);
    const roster = factoryRoster(ctx,big,direct);
    const key = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
    const make = profile === "typedSpeciesGate" ? planGate :
      profile === "typedSpeciesRegionArgs" ? planRegion :
      profile === "typedSpeciesIdentity" ? planIdentity :
      profile === "typedSpeciesCount" ? planCount :
      resizeProfile(profile) ? planResize : planDefault;
    const plan = make(ctx,{path,name,method,big,extra});
    let entries = 0, visits = 0, active;
    plan.install(() => active);
    ctx[key] = new Proxy(ctx[key],{
      apply(fn,receiver,args) {
        assert.equal(entries++,0,path);
        assert.equal(args.length,direct ? 3 : 1,path);
        if (direct) {
          assert.equal(args[1],null,path);
          assert.deepEqual(Array.from(args[2]),["passthrough"],path);
        }
        const visit = new Proxy(args[0],{
          apply(body,self,pair) {
            assert.equal(pair.length,2,path);
            const [ctor,bound] = pair;
            const entry = roster[visits++];
            assert.equal(ctor,entry.ctor,path);
            assert.equal(bound.name,entry.name,path);
            active = {ctor,allocations:0,attempts:0,countChecks:0,later:0,
              resizable:/^bound make(Resizable|Grown|Shrunk)ArrayBuffer$/.test(entry.name)};
            const factory = new Proxy(bound,{
              apply(make,that,inputs) {
                assert.equal(active.allocations++,0,path);
                assert.equal(inputs.length,1,path);
                plan.input(inputs[0]);
                return Reflect.apply(make,that,inputs);
              },
            });
            const result = Reflect.apply(body,self,[plan.prepare ? plan.prepare(active) : ctor,factory]);
            assert.equal(active.allocations,resizeProfile(profile) ? 0 : 1,path);
            plan.finish(active);
            active = undefined;
            return result;
          },
        });
        return Reflect.apply(fn,receiver,[visit,...args.slice(1)]);
      },
    });
    return completion => {
      assert.equal(entries,1,path);
      if (extra) {
        const stop = roster.findIndex(e => e.name === "bound makeResizableArrayBuffer");
        assert.ok(stop >= 0 && active && active.failure,path);
        assert.equal(visits,stop + 1,path);
        assert.equal(active.allocations,1,path);
        assert.equal(active.attempts,1,path);
        assert.deepEqual(active.events,["construct","compare"],path);
        assert.equal(completion,active.failure,path);
        assert.equal(completion.message,active.reason + " (Testing with " + active.ctor.name +
          " and makeResizableArrayBuffer.)",path);
        return;
      }
      assert.equal(completion,undefined,path);
      assert.equal(visits,roster.length,path);
      assert.equal(active,undefined,path);
    };
  };
}
