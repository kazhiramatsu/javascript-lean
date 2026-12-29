import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const cases = new Map([
  ["test/built-ins/TypedArray/prototype/fill/BigInt/fill-values-non-numeric-throw.js",{big:true,failure:true}],
  ["test/built-ins/TypedArray/prototype/fill/BigInt/fill-values-non-numeric.js",{big:true,failure:false}],
  ["test/built-ins/TypedArray/prototype/fill/fill-values-non-numeric.js",{big:false,failure:false}],
]);

export function typedFillCoerceProfile(path) {
  if (cases.has(path)) return "typedFillCoerce";
}

export function typedFillCoerceMetadata(row,profile) {
  assert.ok(profile === "typedFillCoerce" && cases.has(row.path),row.path);
  const features = cases.get(row.path).big ? ["BigInt","TypedArray"] : ["TypedArray"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js"],
      ["assert.js","sta.js","testTypedArray.js"]],row.path);
}

export function typedFillCoercePlan(row,source,harness,profile) {
  typedFillCoerceMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,cases.get(row.path));
}

function watch(ctx,value,path,events,undo) {
  for (const key of ["valueOf","toString"]) {
    const owner = Object.hasOwn(value,key) ? value : ctx.Object.prototype;
    const d = Object.getOwnPropertyDescriptor(owner,key);
    const proxy = new Proxy(d.value,{
      apply(fn,self,args) {
        if (self !== value) return Reflect.apply(fn,self,args);
        assert.equal(args.length,0,path);
        const result = Reflect.apply(fn,self,args);
        events.push([key,result]);
        return result;
      }
    });
    Object.defineProperty(owner,key,{...d,value:proxy});
    undo.push(() => Object.defineProperty(owner,key,d));
  }
}

function observe(ctx,path,{big,failure}) {
  const roster = factoryRoster(ctx,big,false,true);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const cell = n => big ? BigInt(n) : n;
  const seed = cell(42);
  const rows = failure ? [[undefined,ctx.TypeError],[null,ctx.TypeError],["nonsense",ctx.SyntaxError]] :
    [...(big ? [] : [[null,0]]),[false,0],[true,1],["7",7],["first",7],["second",7]];
  const fresh = new WeakSet();
  let visits = 0, helpers = 0, s;
  const finish = () => {
    ++s.index;
    s.phase = failure ? "call" : "factory";
  };

  const proto = ctx.TypedArray.prototype;
  proto.fill = new Proxy(proto.fill,{
    apply(fn,self,args) {
      assert.equal(s.phase,failure ? "expecting" : "call",path);
      assert.equal(self,s.target,path);
      assert.equal(args.length,1,path);
      assert.deepEqual(Array.from(self),[seed],path);
      const x = args[0];
      const [input,expected] = rows[s.index];
      const events = [], undo = [];
      let result;
      try {
        if (input === "first" || input === "second") {
          assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(x),input === "first" ? ["toString","valueOf"] : ["toString"],path);
          watch(ctx,x,path,events,undo);
        } else assert.equal(x,input,path);
        try {
          result = Reflect.apply(fn,self,args);
        } catch (error) {
          assert.ok(failure,path);
          assert.equal(error.constructor,expected,path);
          assert.deepEqual(events,[],path);
          assert.deepEqual(Array.from(self),[seed],path);
          s.phase = "caught";
          throw error;
        }
      } finally {
        for (const restore of undo.reverse()) restore();
      }
      assert.ok(!failure,path);
      if (input === "first") {
        assert.deepEqual(events,[["valueOf",cell(7)]],path);
      } else if (input === "second") {
        assert.equal(events.length,2,path);
        assert.equal(events[0][0],"valueOf",path);
        assert.equal(events[0][1],x,path);
        assert.deepEqual(events[1],["toString","7"],path);
      } else assert.deepEqual(events,[],path);
      assert.equal(result,self,path);
      assert.deepEqual(Array.from(self),[cell(expected)],path);
      s.phase = "compare";
      return result;
    }
  });

  const assertion = failure ? "throws" : "sameValue";
  ctx.assert[assertion] = new Proxy(ctx.assert[assertion],{
    apply(fn,self,args) {
      const expected = rows[s.index][1];
      if (failure) {
        assert.equal(s.phase,"call",path);
        assert.equal(args[0],expected,path);
        s.phase = "expecting";
      } else {
        assert.equal(s.phase,"compare",path);
        assert.equal(args[0],cell(expected),path);
        assert.equal(args[1],cell(expected),path);
      }
      const out = Reflect.apply(fn,self,args);
      if (failure) assert.equal(s.phase,"caught",path);
      finish();
      return out;
    }
  });

  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(++helpers,1,path);
      assert.equal(args.length,4,path);
      assert.equal(args[1],null,path);
      assert.equal(args[2],null,path);
      assert.deepEqual(Array.from(args[3]),["immutable"],path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[visits++];
          const C = row.ctor;
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],C,path);
          assert.equal(pair[1].name,row.name,path);
          s = {index:0,phase:"factory"};
          const make = new Proxy(pair[1],{
            apply(factory,receiver,values) {
              assert.equal(s.phase,"factory",path);
              assert.equal(values.length,1,path);
              assert.deepEqual(Array.from(values[0]),[seed],path);
              s.input = Reflect.apply(factory,receiver,values);
              s.phase = "construct";
              return s.input;
            }
          });
          const ctor = new Proxy(C,{
            construct(target,values) {
              assert.equal(s.phase,"construct",path);
              assert.equal(values.length,1,path);
              assert.equal(values[0],s.input,path);
              const view = Reflect.construct(target,values,target);
              assert.ok(!fresh.has(view),path);
              fresh.add(view);
              assert.equal(Object.getPrototypeOf(view),C.prototype,path);
              assert.deepEqual(Array.from(view),[seed],path);
              s.target = view;
              s.phase = "call";
              return view;
            }
          });
          const out = Reflect.apply(body,that,[ctor,make]);
          assert.equal(s.index,rows.length,path);
          assert.equal(s.phase,failure ? "call" : "factory",path);
          s = undefined;
          return out;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([helpers,visits],[1,roster.length],path);
  };
}
