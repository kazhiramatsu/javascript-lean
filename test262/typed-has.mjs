import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const directory = /^test\/built-ins\/TypedArrayConstructors\/internals\/HasProperty\/(BigInt\/)?(abrupt-from-ordinary-has-parent-hasproperty|inherited-property)\.js$/;
export const typedHasProfile = path => directory.test(path) ? "typedHas" : undefined;

export function typedHasMetadata(row,profile) {
  const [,family,stem] = directory.exec(row.path) ?? [];
  assert.ok(stem && profile === "typedHas",row.path);
  const proxy = stem.startsWith("abrupt");
  const features = [...(proxy ? ["align-detached-buffer-semantics-with-web-reality"] : []),
    ...(family ? ["BigInt"] : []),"Reflect",...(proxy ? ["Proxy"] : []),"TypedArray"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js"],Array.from(helpers.keys())],row.path);
}

export function typedHasPlan(row,source,harness,profile) {
  typedHasMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const [,family,stem] = directory.exec(row.path);
  return ctx => observe(ctx,row.path,!!family,stem.startsWith("abrupt"));
}

function observe(ctx,path,big,traps) {
  const name = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const holder = ctx.TypedArray.prototype;
  const roster = factoryRoster(ctx,big);
  const keys = traps ? [0,1,"foo","foo"] : ["subarray","foo","bar","baz","42"];
  const answers = traps ? [true,false,undefined,true] : [true,true,true,false,false];
  const fresh = new Set();
  let calls = 0, cursor = 0, active, parent;
  function checkNew(view) {
    assert.ok(!fresh.has(view),path);
    fresh.add(view);
    assert.equal(active.phase,"new",path);
    assert.equal(Object.getPrototypeOf(view),active.ctor.prototype,path);
    assert.equal(view.length,1,path);
    assert.equal(view[0],big ? 0n : 0,path);
    active.view = view;
    active.phase = "has";
  }
  if (traps) {
    ctx.Proxy = new Proxy(ctx.Proxy,{
      construct(fn,args) {
        assert.equal(parent,undefined,path);
        const [target,handler] = args;
        assert.equal(target,holder,path);
        assert.deepEqual(Reflect.ownKeys(handler),["has"],path);
        handler.has = new Proxy(handler.has,{
          apply(method,self,argv) {
            assert.equal(self,handler,path);
            assert.equal(argv.length,2,path);
            assert.equal(argv[0],holder,path);
            assert.equal(argv[1],"foo",path);
            assert.equal(active.phase,"trap",path);
            active.phase = "throw";
            try {
              return Reflect.apply(method,self,argv);
            } catch (error) {
              assert.equal(Object.getPrototypeOf(error),ctx.Test262Error.prototype,path);
              assert.ok(!fresh.has(error),path);
              fresh.add(error);
              active.error = error;
              throw error;
            }
          }
        });
        parent = Reflect.construct(fn,args);
        return parent;
      }
    });
    ctx.Object.setPrototypeOf = new Proxy(ctx.Object.setPrototypeOf,{
      apply(fn,self,args) {
        checkNew(args[0]);
        assert.equal(args[1],parent,path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,active.view,path);
        assert.equal(Object.getPrototypeOf(result),parent,path);
        return result;
      }
    });
    ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
      apply(fn,self,args) {
        if (!active) return Reflect.apply(fn,self,args);
        assert.equal(active.phase,"define",path);
        assert.equal(args[0],active.view,path);
        assert.equal(args[1],"foo",path);
        assert.deepEqual({...args[2]},{value:42},path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,active.view,path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(result,"foo"),
          {value:42,writable:false,enumerable:false,configurable:false},path);
        active.phase = "has";
        return result;
      }
    });
  }
  ctx.Reflect.has = new Proxy(ctx.Reflect.has,{
    apply(fn,self,args) {
      const a = active;
      if (!traps && !a.i) {
        checkNew(args[0]);
        assert.equal(Object.getPrototypeOf(a.ctor.prototype),holder,path);
        assert.equal(Object.getOwnPropertyDescriptor(a.ctor.prototype,"bar").value,42,path);
      }
      assert.equal(a.phase,"has",path);
      assert.equal(self,ctx.Reflect,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],a.view,path);
      assert.equal(args[1],keys[a.i],path);
      if (traps && a.i === 2) {
        a.phase = "trap";
        try {
          Reflect.apply(fn,self,args);
        } catch (error) {
          assert.equal(a.phase,"throw",path);
          assert.equal(error,a.error,path);
          a.phase = "define";
          a.i++;
          throw error;
        }
        assert.fail(path);
      }
      const b = Reflect.apply(fn,self,args);
      assert.equal(b,answers[a.i],path);
      a.phase = "assert";
      return b;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(active.phase,"assert",path);
      const answer = answers[active.i++];
      assert.deepEqual(Array.from(args).slice(0,2),[answer,answer],path);
      active.phase = active.i === keys.length ? "done" : "has";
      return Reflect.apply(fn,self,args);
    }
  });
  ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      assert.equal(args.length,1,path);
      assert.equal(calls++,0,path);
      if (traps) assert.equal(ctx.proxy,parent,path);
      else {
        assert.equal(Object.getOwnPropertyDescriptor(holder,"foo").value,42,path);
        assert.equal(Object.getOwnPropertyDescriptor(holder,"42").value,true,path);
        assert.equal(typeof Object.getOwnPropertyDescriptor(holder,"subarray").value,"function",path);
      }
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {ctor:row.ctor,phase:"make",i:0};
          const make = new Proxy(pair[1],{
            apply(factory,receiver,input) {
              assert.equal(active.phase,"make",path);
              assert.deepEqual(Array.from(input),[1],path);
              const arg = Reflect.apply(factory,receiver,input);
              active.phase = "new";
              return arg;
            }
          });
          const result = Reflect.apply(body,that,[pair[0],make]);
          assert.equal(active.phase,"done",path);
          active = undefined;
          return result;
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
