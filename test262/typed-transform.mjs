import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const plans = {
  map: {
    "callbackfn-return-affects-returned-object":"multiply",
    "callbackfn-return-does-not-copy-non-integer-properties":"extra",
    "return-new-typedarray-from-empty-length":"empty",
    "return-new-typedarray-from-positive-length":"copy",
  },
  filter: {
    "result-does-not-share-buffer":"separate",
    "result-empty-callbackfn-returns-false":"none",
    "result-full-callbackfn-returns-true":"all",
    "values-are-set":"threshold",
    "callbackfn-called-before-ctor":"beforeCtor",
    "callbackfn-called-before-species":"beforeSpecies",
  },
};
const directory = /^test\/built-ins\/TypedArray\/prototype\/(map|filter)\/(BigInt\/)?([a-z-]+)\.js$/;

function script(path) {
  const parts = directory.exec(path);
  if (!parts) return;
  const [,method,family,name] = parts;
  if (!Object.hasOwn(plans[method],name)) return;
  const type = plans[method][name], big = !!family;
  if (type === "beforeCtor" || type === "beforeSpecies") {
    const features = [...(big ? ["BigInt"] : []),"Symbol.species","TypedArray"];
    return {method,big,type,features,order:true,profile:"typedFilterOrder"};
  }
  const compare = type === "all" || type === "threshold";
  const symbol = type === "all" || type === "extra";
  const features = [...(big ? ["BigInt"] : []),...(symbol ? ["Symbol"] : []),"TypedArray"];
  const profile = compare ? "typedTransformCompare" : "typedTransform";
  return {method,big,type,compare,features,profile};
}

export function typedTransformProfile(path) {
  return script(path)?.profile;
}

export function typedTransformMetadata(row,profile) {
  const spec = script(row.path);
  assert.ok(spec && profile === spec.profile,row.path);
  const includes = ["testTypedArray.js",...(spec.compare ? ["compareArray.js"] : [])];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],spec.features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedTransformPlan(row,source,harness,profile) {
  typedTransformMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const spec = script(row.path);
  return ctx => observe(ctx,row.path,spec,arrange(spec));
}

const obj = Symbol(), sym = Symbol(), array = Symbol();

function arrange({big,type,order}) {
  if (order) return {source:42,before:Array(42).fill(big ? 0n : 0),rows:null,
    steps:[{reply:()=>undefined,output:[]}]};
  const n = i => big ? BigInt(i) : i;
  const shape = {
    multiply:[1,2,4],extra:[7,8],empty:0,copy:3,separate:[40,41,42],
    none:3,all:[40,41,42],threshold:[41,1,42,7],
  }[type];
  const source = typeof shape === "number" ? shape : shape.map(n);
  const before = typeof source === "number" ? Array(source).fill(n(0)) : source;
  const rows = type === "none" ? [false,"",0,-0,NaN,undefined,null] :
    type === "all" ? [true,1,"test262",sym,obj,array,-1,Infinity,-Infinity,0.1,-0.1] : null;
  const identity = {reply:x=>x,output:before};
  const keep = {reply:()=>true,output:before};
  const steps = rows ? rows.map(() => ({reply:(_,v)=>v,output:type === "none" ? [] : before})) :
    ({
      multiply:[{reply:x=>x*n(3),output:[3,6,12].map(n)}],
      extra:[{reply:()=>n(0),output:[0,0].map(n)}],empty:[identity],copy:[identity],
      separate:[keep,{reply:()=>false,output:[]}],
      threshold:[keep,{reply:x=>x>n(40),output:[41,42].map(n)}],
    })[type];
  return {source,before,rows,steps,zero:n(0)};
}

function observe(ctx,path,{method,big,type,order},{source,before,rows,steps,zero}) {
  const roster = factoryRoster(ctx,big);
  const proto = ctx.TypedArray.prototype;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const map = method === "map";
  const seen = new Set();
  let calls = 0, cursor = 0, active;
  function fresh(x) {
    assert.ok(!seen.has(x),path);
    seen.add(x);
  }
  function captured(actual,want) {
    if (want === sym) {
      fresh(actual);
      assert.equal(typeof actual,"symbol",path);
      assert.equal(actual.description,"1",path);
    } else if (want === obj || want === array) {
      fresh(actual);
      assert.equal(Object.getPrototypeOf(actual),want === obj ? ctx.Object.prototype : ctx.Array.prototype,path);
      assert.deepEqual(Reflect.ownKeys(actual),want === obj ? [] : ["length"],path);
    } else assert.equal(actual,want,path);
  }
  if (rows) {
    ctx.Array.prototype.forEach = new Proxy(ctx.Array.prototype.forEach,{
      apply(fn,self,args) {
        if (!active || self.length !== rows.length) return Reflect.apply(fn,self,args);
        assert.ok(!active.traversed && active.created,path);
        active.traversed = true;
        assert.equal(args.length,1,path);
        let j = 0;
        args[0] = new Proxy(args[0],{
          apply(cb,that,input) {
            const [x,i,outer] = input;
            assert.equal(that,undefined,path);
            assert.equal(input.length,3,path);
            assert.equal(i,j++,path);
            assert.equal(i,active.position,path);
            assert.equal(outer,self,path);
            captured(x,rows[i]);
            active.captured = x;
            const out = Reflect.apply(cb,that,input);
            assert.equal(active.position,i+1,path);
            assert.equal(self[i],x,path);
            return out;
          }
        });
        const out = Reflect.apply(fn,self,args);
        assert.equal(j,rows.length,path);
        return out;
      }
    });
  }

  // The getter is part of these source programs. Preserve its receiver,
  // attributes, arguments and return value, recording its exact entry time.
  if (order) {
    const symbol = type === "beforeSpecies";
    const expected = symbol ? ctx.Symbol.species : "constructor";
    ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
      apply(fn,self,args) {
        if (!active || args[1] !== expected) return Reflect.apply(fn,self,args);
        const [holder,,desc] = args;
        assert.ok(active.created && !active.holder,path);
        active.holder = holder;
        if (symbol) captured(holder,obj);
        else {
          assert.equal(Object.getPrototypeOf(holder),active.ctor.prototype,path);
          const old = Object.getOwnPropertyDescriptor(holder,"constructor");
          assert.ok(old.writable && old.enumerable && old.configurable,path);
          captured(old.value,obj);
        }
        assert.deepEqual(Reflect.ownKeys(desc),["get"],path);
        desc.get = new Proxy(desc.get,{
          apply(getter,that,input) {
            assert.equal(that,holder,path);
            assert.equal(input.length,0,path);
            const state = active.watched;
            assert.equal(state.phase++,0,path);
            assert.equal(state.count,before.length,path);
            const out = Reflect.apply(getter,that,input);
            assert.equal(out,undefined,path);
            return out;
          }
        });
        const out = Reflect.apply(fn,self,args);
        assert.equal(out,holder,path);
        const actual = Object.getOwnPropertyDescriptor(out,expected);
        assert.equal(actual.get,desc.get,path);
        assert.equal(actual.set,undefined,path);
        assert.deepEqual([actual.enumerable,actual.configurable],[!symbol,!symbol],path);
        return out;
      }
    });
  }

  // Only the independent observation realm installs these relays. Forward
  // the native species getter with the actual constructor as receiver.
  function relay(self,C,state,step) {
    const species = ctx.Symbol.species;
    assert.ok(!Object.hasOwn(self,"constructor") && !Object.hasOwn(C,species),path);
    Object.defineProperty(self,"constructor",{configurable:true,get() {
      assert.equal(this,self,path);
      assert.equal(state.phase++,0,path);
      assert.equal(state.count,map ? 0 : before.length,path);
      const ctor = Reflect.get(Object.getPrototypeOf(self),"constructor",this);
      assert.equal(ctor,C,path);
      return ctor;
    }});
    Object.defineProperty(C,species,{configurable:true,get() {
      assert.equal(this,C,path);
      assert.equal(state.phase++,1,path);
      const ctor = Reflect.get(Object.getPrototypeOf(C),species,this);
      assert.equal(ctor,C,path);
      // Preserve native allocation and the concrete prototype, and retain
      // the destination for prefix observations on subsequent callbacks.
      return new Proxy(ctor,{
        construct(target,args,newTarget) {
          assert.equal(state.phase++,2,path);
          assert.equal(target,C,path);
          assert.notEqual(newTarget,target,path);
          // Construct traps can receive argument arrays from the tested realm.
          assert.equal(args.length,1,path);
          assert.equal(args[0],step.output.length,path);
          const result = Reflect.construct(target,args,target);
          fresh(result);
          fresh(result.buffer);
          assert.equal(Object.getPrototypeOf(result),C.prototype,path);
          assert.deepEqual(Array.from(result),Array(step.output.length).fill(zero),path);
          state.result = result;
          return result;
        }
      });
    }});
    return () => {delete C[species]; delete self.constructor;};
  }

  proto[method] = new Proxy(proto[method],{
    apply(fn,self,args) {
      const C = active.ctor;
      const step = steps[active.position++];
      assert.equal(args.length,1,path);
      assert.equal(Object.getPrototypeOf(self),C.prototype,path);
      assert.deepEqual(Array.from(self),before,path);
      if (active.position === 1) {
        fresh(self);
        fresh(self.buffer);
        active.self = self;
      } else assert.equal(self,active.self,path);
      if (type === "extra") {
        const syms = Object.getOwnPropertySymbols(self);
        assert.equal(syms.length,1,path);
        captured(syms[0],sym);
        assert.equal(self.foo,42,path);
        assert.equal(self[syms[0]],1,path);
      }
      const state = {count:0,phase:0};
      if (order) {
        const holder = type === "beforeSpecies" ? Object.getOwnPropertyDescriptor(self,"constructor").value : self;
        assert.equal(holder,active.holder,path);
        active.watched = state;
      }
      const restore = order ? () => {active.watched = null;} : relay(self,C,state,step);
      args[0] = new Proxy(args[0],{
        apply(cb,that,input) {
          const i = state.count++;
          assert.equal(that,undefined,path);
          assert.equal(input.length,3,path);
          assert.ok(i<before.length,path);
          assert.equal(input[0],before[i],path);
          assert.equal(input[1],i,path);
          assert.equal(input[2],self,path);
          assert.equal(state.phase,map ? 3 : 0,path);
          if (map) {
            for (let j=0;j<before.length;j++) assert.equal(state.result[j],j<i ? step.output[j] : zero,path);
          }
          const answer = Reflect.apply(cb,that,input);
          assert.equal(answer,step.reply(before[i],active.captured),path);
          return answer;
        }
      });
      let result;
      try {result = Reflect.apply(fn,self,args);} finally {restore();}
      assert.deepEqual([state.count,state.phase],[before.length,order ? 1 : 3],path);
      if (order) {
        fresh(result);
        fresh(result.buffer);
      } else assert.equal(result,state.result,path);
      assert.equal(result.constructor,C,path);
      assert.ok(result instanceof C && result.buffer !== self.buffer,path);
      assert.deepEqual(Array.from(result),step.output,path);
      assert.deepEqual(Array.from(self),before,path);
      if (type === "extra") {
        assert.ok(!Object.hasOwn(result,"foo"),path);
        assert.deepEqual(Object.getOwnPropertySymbols(result),[],path);
      }
      return result;
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(args.length,1,path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {ctor:row.ctor,created:false,position:0};
          const factory = new Proxy(pair[1],{
            apply(make,receiver,input) {
              assert.equal(input.length,1,path);
              assert.equal(active.created,false,path);
              active.created = true;
              if (Array.isArray(source)) {
                assert.ok(Array.isArray(input[0]),path);
                assert.deepEqual(Array.from(input[0]),source,path);
              } else assert.equal(input[0],source,path);
              return Reflect.apply(make,receiver,input);
            }
          });
          const out = Reflect.apply(body,that,[pair[0],factory]);
          if (rows) assert.equal(active.traversed,true,path);
          assert.equal(active.created,true,path);
          assert.equal(active.position,steps.length,path);
          active = undefined;
          return out;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor],[1,roster.length],path);
  };
}
