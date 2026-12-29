import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const cases = new Map([
  ["test/built-ins/TypedArray/prototype/set/BigInt/array-arg-offset-tointeger.js",{big:true,shape:"inline"}],
  ["test/built-ins/TypedArray/prototype/set/BigInt/typedarray-arg-offset-tointeger.js",{big:true,shape:"typed"}],
  ["test/built-ins/TypedArray/prototype/set/array-arg-offset-tointeger.js",{big:false,shape:"inline"}],
  ["test/built-ins/TypedArray/prototype/set/typedarray-arg-offset-tointeger.js",{big:false,shape:"typed"}],
  ["test/built-ins/TypedArray/prototype/set/BigInt/array-arg-set-values.js",{big:true,shape:"pair"}],
  ["test/built-ins/TypedArray/prototype/set/array-arg-set-values.js",{big:false,shape:"pair"}],
]);

export function typedSetOffsetProfile(path) {
  if (cases.has(path)) return "typedSetOffset";
}

export function typedSetOffsetMetadata(row,profile) {
  assert.ok(profile === "typedSetOffset" && cases.has(row.path),row.path);
  const features = cases.get(row.path).big ? ["BigInt","TypedArray"] : ["TypedArray"];
  const includes = ["testTypedArray.js","compareArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],
    row.path);
}

export function typedSetOffsetPlan(row,source,harness,profile) {
  typedSetOffsetMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,cases.get(row.path));
}

const leading = ["","0",false,0.1,0.9,-0.5,1.1,NaN,null,undefined];
const taps = ["valueOf","toString"];

function offsetCase(ctx,x,index,events,restore,path) {
  if (index < leading.length) {
    assert.equal(x,leading[index],path);
    return {offset:index === 6 ? 1 : 0,calls:[]};
  }
  if (index === 13 || index === 14) {
    assert.equal(x,index === 13 ? true : "1",path);
    return {offset:1,calls:[]};
  }
  const array = index === 11 || index === 12 || index === 15;
  if (array) {
    assert.ok(Array.isArray(x),path);
    assert.deepEqual(Array.from(x),index === 11 ? [] : [index === 12 ? 0 : 1],path);
  } else {
    assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(x),index === 10 ? [] : [taps[index - 16]],path);
  }
  const own = index === 16 || index === 17 ? taps[index - 16] : undefined;
  for (const name of taps) {
    const isCustom = name === own;
    const owner = isCustom ? x : array && name === "toString" ?
      ctx.Array.prototype : ctx.Object.prototype;
    const original = Object.getOwnPropertyDescriptor(owner,name);
    const value = new Proxy(original.value,{
      apply(fn,self,args) {
        if (self !== x) return Reflect.apply(fn,self,args);
        assert.equal(args.length,0,path);
        events.push(name);
        const result = Reflect.apply(fn,self,args);
        const expected = isCustom ? 1 : name === "valueOf" ? x : array ?
          (index === 11 ? "" : index === 12 ? "0" : "1") : "[object Object]";
        assert.equal(result,expected,path);
        return result;
      }
    });
    Object.defineProperty(owner,name,{...original,value});
    restore.push(() => Object.defineProperty(owner,name,original));
  }
  return {offset:index >= 15 ? 1 : 0,calls:index === 16 ? ["valueOf"] : [...taps]};
}

function watchRead(source,key,events,restore,path) {
  const d = Object.getOwnPropertyDescriptor(source,key);
  assert.ok(d.configurable && Object.hasOwn(d,"value"),path);
  Object.defineProperty(source,key,{
    get() {
      assert.equal(this,source,path);
      events.push(key);
      return d.value;
    },
    configurable:true,enumerable:d.enumerable
  });
  restore.push(() => Object.defineProperty(source,key,d));
}

function observe(ctx,path,{big,shape}) {
  const typed = shape === "typed";
  const paired = shape === "pair";
  const count = paired ? 6 : 18;
  const roster = factoryRoster(ctx,big,false,true);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const cells = xs => xs.map(n => big ? BigInt(n) : n);
  const input = paired ? cells([1,2,3,4]) : cells([1,2]);
  const primary = cells(paired ? [42,43] : [42]);
  const other = cells([7,17]);
  const seen = new WeakSet();
  const fresh = x => {
    assert.ok(!seen.has(x),path);
    seen.add(x);
  };
  let visits = 0, helpers = 0, s;
  const proto = ctx.TypedArray.prototype;
  proto.set = new Proxy(proto.set,{
    apply(fn,self,args) {
      assert.equal(s.phase,"invoke",path);
      assert.equal(self,s.target,path);
      assert.deepEqual(Array.from(self),input,path);
      assert.equal(args.length,2,path);
      const [source,arg] = args;
      const record = paired && s.index >= 3;
      const values = record ? other : primary;
      if (typed) {
        assert.equal(source,s.saved,path);
        assert.notEqual(source.buffer,self.buffer,path);
      } else if (paired) {
        const slot = record ? "second" : "first";
        if (s.index % 3 === 0) {
          fresh(source);
          s[slot] = source;
        }
        assert.equal(source,s[slot],path);
        assert.equal(Array.isArray(source),!record,path);
      } else {
        assert.ok(Array.isArray(source),path);
        fresh(source);
      }
      assert.equal(source.length,values.length,path);
      assert.deepEqual(Array.from(source),values,path);
      const restore = [], events = [];
      let out;
      try {
        const {offset,calls} = paired ? {offset:s.index % 3,calls:[]} :
          offsetCase(ctx,arg,s.index,events,restore,path);
        if (paired) assert.equal(arg,offset,path);
        if (!typed) {
          if (record) calls.push("length");
          for (let i = 0; i < values.length; ++i) calls.push(String(i));
          for (const key of calls) {
            if (key !== "valueOf" && key !== "toString") watchRead(source,key,events,restore,path);
          }
        }
        out = Reflect.apply(fn,self,args);
        assert.equal(out,undefined,path);
        assert.deepEqual(events,calls,path);
        s.expected = input.slice();
        s.expected.splice(offset,values.length,...values);
      } finally {
        for (const undo of restore.reverse()) undo();
      }
      assert.deepEqual(Array.from(source),values,path);
      assert.deepEqual(Array.from(self),s.expected,path);
      s.phase = "compare";
      return out;
    }
  });
  const finish = () => {
    ++s.index;
    s.phase = "factory";
  };
  ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      assert.equal(s.phase,"compare",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],s.target,path);
      assert.deepEqual(Array.from(args[1]),s.expected,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      if (paired) s.phase = "result";
      else finish();
      return result;
    }
  });
  if (paired) {
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
      apply(fn,self,args) {
        assert.equal(s.phase,"result",path);
        assert.equal(args[0],undefined,path);
        assert.equal(args[1],undefined,path);
        const result = Reflect.apply(fn,self,args);
        finish();
        return result;
      }
    });
  }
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
          s = {phase:"factory",index:0};
          const make = new Proxy(pair[1],{
            apply(factory,receiver,values) {
              assert.equal(s.phase,"factory",path);
              assert.equal(values.length,1,path);
              assert.ok(Array.isArray(values[0]),path);
              s.input = typed && !s.saved ? primary : input;
              assert.deepEqual(Array.from(values[0]),s.input,path);
              s.made = Reflect.apply(factory,receiver,values);
              s.phase = "construct";
              return s.made;
            }
          });
          const ctor = new Proxy(C,{
            construct(target,values) {
              assert.equal(s.phase,"construct",path);
              assert.equal(values.length,1,path);
              assert.equal(values[0],s.made,path);
              const value = Reflect.construct(target,values,target);
              fresh(value);
              fresh(value.buffer);
              assert.equal(Object.getPrototypeOf(value),C.prototype,path);
              assert.deepEqual(Array.from(value),s.input,path);
              if (typed && !s.saved) {
                s.saved = value;
                s.phase = "factory";
              } else {
                s.target = value;
                s.phase = "invoke";
              }
              return value;
            }
          });
          const out = Reflect.apply(body,that,[ctor,make]);
          assert.equal(s.index,count,path);
          assert.equal(s.phase,"factory",path);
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
