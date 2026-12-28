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
const gate = new Set([
  "ctor-abrupt","ctor-returns-throws","species-abrupt","species-returns-throws",
  "species-custom-ctor-throws","species-custom-ctor-length-throws",
]);

export function speciesProfile(path) {
  const [,method,,name] = prefix.exec(path) ?? [];
  if (gate.has(name) && !(method === "subarray" && name === "species-custom-ctor-length-throws"))
    return "typedSpeciesGate";
}

export function speciesMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === speciesProfile(path),path);
  const [,,group,name] = prefix.exec(path);
  const symbols = name.startsWith("species-") ? ["Symbol.species"] :
    name === "ctor-returns-throws" ? ["Symbol"] : [];
  const features = [...(group ? ["BigInt"] : []),...symbols,"TypedArray"];
  const includes = ["testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],path);
}

function planGate(ctx,{path,name,method,big}) {
  const convert = big ? BigInt : Number;
  const constructorKey = name.startsWith("ctor-");
  const values = (constructorKey ? [40,41,42,43] : [0,0]).map(convert);
  const wantsCallback = method === "filter" || method === "map";
  const getter = name.endsWith("-abrupt");
  const custom = name.startsWith("species-custom-");
  const short = name === "species-custom-ctor-length-throws";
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
        const now = g.current = {ctor:g.ctor,events:[]};
        const out = Reflect.apply(fn,self,args);
        assert.equal(out,undefined,path);
        assert.ok(now.error,path);
        const expected = ["method"];
        if (method === "filter") for (const _ of values) expected.push("callback");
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

export function typedSpeciesPlan(row,source,harness,profile) {
  speciesMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const [,method,group,name] = prefix.exec(path);
  const big = !!group;
  return ctx => {
    const roster = factoryRoster(ctx,big);
    const key = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
    const plan = planGate(ctx,{path,name,method,big});
    let entries = 0, visits = 0, active;
    plan.install(() => active);
    ctx[key] = new Proxy(ctx[key],{
      apply(fn,receiver,args) {
        assert.equal(entries++,0,path);
        assert.equal(args.length,1,path);
        const visit = new Proxy(args[0],{
          apply(body,self,pair) {
            assert.equal(pair.length,2,path);
            const [ctor,bound] = pair;
            const entry = roster[visits++];
            assert.equal(ctor,entry.ctor,path);
            assert.equal(bound.name,entry.name,path);
            active = {ctor,allocations:0,attempts:0,countChecks:0,
              resizable:/^bound make(Resizable|Grown|Shrunk)ArrayBuffer$/.test(entry.name)};
            const factory = new Proxy(bound,{
              apply(make,that,inputs) {
                assert.equal(active.allocations++,0,path);
                assert.equal(inputs.length,1,path);
                plan.input(inputs[0]);
                return Reflect.apply(make,that,inputs);
              },
            });
            const result = Reflect.apply(body,self,[ctor,factory]);
            assert.equal(active.allocations,1,path);
            plan.finish(active);
            active = undefined;
            return result;
          },
        });
        return Reflect.apply(fn,receiver,[visit]);
      },
    });
    return completion => {
      assert.equal(completion,undefined,path);
      assert.equal(entries,1,path);
      assert.equal(visits,roster.length,path);
      assert.equal(active,undefined,path);
    };
  };
}
