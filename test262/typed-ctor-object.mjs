import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

function spec(path) {
  const [,family,stem] = /^test\/built-ins\/TypedArrayConstructors\/ctors(-bigint)?\/object-arg\/([^/]+)\.js$/.exec(path) ?? [];
  const big = !!family;
  const kind = ({
    "as-generator-iterable-returns":"generator",
    "iterated-array-changed-by-tonumber":"cut",
    "iterator-is-null-as-array-like":"null",
    "returns":"sparse",
    "iterated-array-with-modified-array-iterator":"pop",
  })[stem];
  if (typeof kind !== "string" || (big && kind !== "generator")) return;
  const feature = big ? "BigInt" : kind === "null" ? "Symbol.iterator" : kind === "sparse" ? "Symbol" : undefined;
  return {path,kind,big,features:feature ? [feature,"TypedArray"] : ["TypedArray"]};
}

export function typedCtorObjectProfile(path) {
  const info = spec(path);
  return info && (info.kind === "pop" ? "typedCtorPop" : "typedCtorObject");
}

export function typedCtorObjectMetadata(row,profile) {
  const info = spec(row.path);
  assert.ok(info && profile === typedCtorObjectProfile(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],info.features,["testTypedArray.js"],
      ["assert.js","sta.js","testTypedArray.js"]],row.path);
}

export function typedCtorObjectPlan(row,source,harness,profile) {
  typedCtorObjectMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  if (profile === "typedCtorPop") return ctx => observePop(ctx,row.path);
  return ctx => observe(ctx,spec(row.path));
}

function observe(ctx,{path,kind,big}) {
  const generator = kind === "generator", cut = kind === "cut", sparse = kind === "sparse";
  const family = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big,true);
  const it = ctx.Symbol.iterator;
  const created = new Set();
  let cursor = 0, active, helpers = 0;

  function iterated(obj) {
    assert.ok(!created.has(obj),path);
    created.add(obj);
    let list;
    if (cut) {
      assert.equal(Object.getPrototypeOf(obj),ctx.Array.prototype,path);
      assert.equal(obj.length,3,path);
      const middle = obj[1];
      list = [0,middle,2];
      middle.valueOf = new Proxy(middle.valueOf,{
        apply(fn,self,args) {
          active.events.push("valueOf");
          assert.equal(self,middle,path);
          assert.equal(args.length,0,path);
          assert.equal(obj.length,3,path);
          for (let i=0;i<3;i++) assert.equal(obj[i],list[i],path);
          const result = Reflect.apply(fn,self,args);
          assert.equal(result,100,path);
          assert.equal(obj.length,0,path);
          for (let i=0;i<3;i++) assert.equal(i in obj,false,path);
          return result;
        },
      });
    } else list = big ? [7n,42n] : [7,42];
    const method = obj[it];
    Object.defineProperty(obj,it,{configurable:true,get() {
      assert.equal(this,obj,path);
      active.events.push("iterator");
      return new Proxy(method,{
        apply(fn,self,args) {
          active.events.push("open");
          assert.equal(self,obj,path);
          assert.equal(args.length,0,path);
          const record = Reflect.apply(fn,self,args);
          assert.equal(record === obj,generator,path);
          const advance = record.next;
          let n = 0;
          Object.defineProperty(record,"next",{configurable:true,get() {
            active.events.push("next");
            assert.equal(this,record,path);
            return new Proxy(advance,{
              apply(fn,receiver,args) {
                assert.equal(receiver,record,path);
                assert.equal(args.length,0,path);
                const done = n === list.length;
                active.events.push(done ? "done" : "item");
                const result = Reflect.apply(fn,receiver,args);
                assert.equal(result.done,done,path);
                assert.equal(result.value,list[n++],path);
                return result;
              },
            });
          }});
          return record;
        },
      });
    }});
    return obj;
  }

  function arrayLike(obj) {
    assert.equal(obj,ctx.obj,path);
    assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
    if (sparse) {
      assert.equal(obj[it],undefined,path);
      assert.deepEqual(Reflect.ownKeys(obj),["0","2","3","4","5","length"],path);
      assert.equal(obj[0],null,path);
      assert.equal(obj[2],42,path);
      assert.equal(obj[3],"7",path);
      assert.equal(obj[4],NaN,path);
      assert.equal(typeof obj[5],"symbol",path);
      assert.equal(obj[5].description,"1",path);
      assert.equal(obj.length,5,path);
    } else {
      assert.equal(obj[it],null,path);
      assert.equal(Object.hasOwn(obj,it),true,path);
      assert.deepEqual([obj.length,obj[0],obj[1]],[2,1,2],path);
    }
    return new Proxy(obj,{
      get(target,key) {
        active.events.push(key === it ? "iterator" : key);
        return Reflect.get(target,key,target);
      },
    });
  }

  function instrument(C) {
    const wrapper = new Proxy(C,{
      construct(target,args,newTarget) {
        assert.equal(newTarget,wrapper,path);
        assert.equal(args.length,1,path);
        active.events.push("construct");
        const obj = (cut || generator ? iterated : arrayLike)(args[0]);
        const result = Reflect.construct(target,[obj],target);
        active.events.push("return");
        assert.ok(!created.has(result),path);
        created.add(result);
        assert.equal(Object.getPrototypeOf(result),C.prototype,path);
        assert.equal(result.constructor,wrapper,path);
        assert.equal(result instanceof C,true,path);
        assert.equal(result.buffer.resizable,false,path);
        assert.equal(result.length,active.cells.length,path);
        assert.equal(result.byteLength,result.length*C.BYTES_PER_ELEMENT,path);
        for (const [i,v] of active.cells.entries()) assert.equal(result[i],v,path);
        assert.equal(result[result.length],undefined,path);
        return result;
      },
    });
    return wrapper;
  }

  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      active.events.push("equal");
      const want = active.answers[active.checked++];
      assert.equal(args.length,2,path);
      assert.equal(args[0],want,path);
      assert.equal(args[1],want,path);
      return Reflect.apply(fn,self,args);
    },
  });
  if (kind === "null") ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      active.events.push("instanceof");
      assert.deepEqual(Array.from(args),[true],path);
      return Reflect.apply(fn,self,args);
    },
  });
  if (sparse) ctx.isFloatTypedArrayConstructor = new Proxy(ctx.isFloatTypedArrayConstructor,{
    apply(fn,self,args) {
      active.events.push("float");
      assert.equal(args.length,1,path);
      assert.equal(args[0],active.wrapper,path);
      const choice = Reflect.apply(fn,self,[active.C]);
      assert.equal(choice,active.float,path);
      return choice;
    },
  });
  function watch(callback,receiver,pair) {
    const row = roster[cursor++];
    assert.equal(pair.length,2,path);
    assert.equal(pair[0],row.ctor,path);
    assert.equal(pair[1].name,row.name,path);
    const C = row.ctor;
    const wrapper = instrument(C);
    const float = /^Float/.test(C.name);
    const missing = float ? NaN : 0;
    const cells = generator ? big ? [7n,42n] : [7,42] :
      sparse ? [0,missing,42,7,missing] : cut ? [0,100,2] : [1,2];
    const answers = sparse ? [5,0,42,7,undefined,wrapper,C.prototype,missing,missing] :
      generator ? [2,...cells,wrapper,C.prototype] : [cells.length,...cells];
    active = {C,wrapper,answers,cells,float,events:[],checked:0};
    // The direct source has already passed in an unmodified realm. In this
    // second realm keep the callback's constructor and prototype.constructor
    // identical for the duration of one visit. The intrinsic receives its
    // real NewTarget. The float-roster identity test uses that same original.
    const saved = Object.getOwnPropertyDescriptor(C.prototype,"constructor");
    assert.equal(saved.value,C,path);
    Object.defineProperty(C.prototype,"constructor",{...saved,value:wrapper});
    let out;
    try {
      out = Reflect.apply(callback,receiver,[wrapper,pair[1]]);
    } finally {
      Object.defineProperty(C.prototype,"constructor",saved);
    }
    const sequence = ["construct","iterator"];
    if (cut || generator) {
      sequence.push("open","next",...Array(cells.length).fill("item"),"done");
      if (cut) sequence.push("valueOf");
    } else sequence.push("length",...cells.map((_,i) => String(i)));
    sequence.push("return");
    if (kind === "null") sequence.push("instanceof");
    for (let i=0;i<answers.length;i++) {
      if (sparse && i === 7) sequence.push("float");
      sequence.push("equal");
    }
    assert.equal(active.checked,answers.length,path);
    assert.deepEqual(active.events,sequence,path);
    assert.equal(out,undefined,path);
    active = undefined;
    return out;
  }
  ctx[family] = new Proxy(ctx[family],{
    apply(fn,self,args) {
      assert.equal(helpers++,0,path);
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      return Reflect.apply(fn,self,[new Proxy(args[0],{apply:watch}),args[1],args[2]]);
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(helpers,1,path);
    assert.equal(cursor,roster.length,path);
    assert.equal(active,undefined,path);
  };
}

// Inspect the roster before user code edits the realm's array iterator.
// Avoid spreading realm arrays after that point: the edited next would
// consume the test's captured values, even in setup and assertions.
function observePop(ctx,path) {
  const roster = factoryRoster(ctx,false,true);
  const proto = ctx.Array.prototype;
  const holder = Object.getPrototypeOf(Reflect.apply(proto.values,new ctx.Array(),[]));
  const old = Object.getOwnPropertyDescriptor(holder,"next");
  let cursor = 0, helpers = 0, active;
  const arrays = new Set(), iterators = new Set();

  function phase(key) {
    assert.ok(active,path);
    assert.equal(key,active.expected[active.index++],path);
  }
  function install() {
    const assignment = Object.getOwnPropertyDescriptor(holder,"next");
    assert.equal(typeof assignment.value,"function",path);
    assert.notEqual(assignment.value,old.value,path);
    assert.deepEqual([assignment.writable,assignment.enumerable,assignment.configurable],
      [true,false,true],path);
    const watched = new Proxy(assignment.value,{
      apply(fn,self,args) {
        phase("next");
        assert.equal(Object.getPrototypeOf(self),holder,path);
        assert.equal(args.length,0,path);
        if (active.step === 0) {
          assert.ok(!iterators.has(self),path);
          iterators.add(self);
          active.receiver = self;
        }
        assert.equal(self,active.receiver,path);
        const result = Reflect.apply(fn,self,args);
        phase("record");
        assert.deepEqual(Reflect.ownKeys(result),["value","done"],path);
        assert.equal(result.done,active.step === 4,path);
        assert.equal(result.value,active.step === 4 ? undefined : 4-active.step,path);
        active.step++;
        return result;
      },
    });
    Object.defineProperty(holder,"next",{...assignment,value:watched});
    proto.pop = new Proxy(proto.pop,{
      apply(fn,self,args) {
        phase("pop");
        assert.equal(args.length,0,path);
        assert.equal(Object.getPrototypeOf(self),proto,path);
        const n = 4-active.step;
        if (n === 4) {
          assert.ok(!arrays.has(self),path);
          arrays.add(self);
          active.values = self;
        }
        assert.equal(self,active.values,path);
        assert.notEqual(self,active.arg,path);
        assert.equal(self.length,n,path);
        for (let i=0;i<n;i++) assert.equal(self[i],i+1,path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,n || undefined,path);
        const remaining = Math.max(0,n-1);
        assert.equal(self.length,remaining,path);
        assert.equal(remaining in self,false,path);
        return result;
      },
    });
    return watched;
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      phase("check");
      const v = [4,4,3,2,1][active.checks++];
      assert.equal(args.length,2,path);
      assert.equal(args[0],v,path);
      assert.equal(args[1],v,path);
      return Reflect.apply(fn,self,args);
    },
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      assert.equal(helpers++,0,path);
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.equal(args[2].length,1,path);
      assert.equal(args[2][0],"passthrough",path);
      const next = install();
      const body = new Proxy(args[0],{
        apply(callback,receiver,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          const expected = ["construct"];
          for (let i=0;i<5;i++) expected.push("next","pop","record");
          expected.push("return","check","check","check","check","check");
          active = {expected,index:0,step:0,checks:0};
          const wrapper = new Proxy(row.ctor,{
            construct(C,items,target) {
              phase("construct");
              assert.equal(target,wrapper,path);
              assert.equal(items.length,1,path);
              const obj = active.arg = items[0];
              assert.equal(Object.getPrototypeOf(obj),proto,path);
              assert.ok(!arrays.has(obj),path);
              arrays.add(obj);
              assert.equal(obj.length,1,path);
              assert.equal(obj[0],0,path);
              assert.equal(holder.next,next,path);
              const out = Reflect.construct(C,items,C);
              phase("return");
              assert.equal(holder.next,next,path);
              assert.equal(obj.length,1,path);
              assert.equal(obj[0],0,path);
              assert.equal(active.values.length,0,path);
              assert.equal(out.length,4,path);
              assert.equal(Object.getPrototypeOf(out),C.prototype,path);
              for (let i=0;i<4;i++) assert.equal(out[i],4-i,path);
              return out;
            },
          });
          const result = Reflect.apply(callback,receiver,[wrapper,pair[1]]);
          assert.equal(result,undefined,path);
          assert.deepEqual([active.index,active.step,active.checks],[expected.length,5,5],path);
          active = undefined;
          return result;
        },
      });
      return Reflect.apply(fn,self,[body,args[1],args[2]]);
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([helpers,cursor,arrays.size,iterators.size],
      [1,roster.length,2*roster.length,roster.length],path);
    assert.equal(active,undefined,path);
  };
}
