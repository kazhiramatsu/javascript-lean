import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/(entries|keys|values)\/(BigInt\/)?(iter-prototype|return-itor)\.js$/;

function scenario(path) {
  const [,kind,family,stem] = directory.exec(path) ?? [];
  if (!kind) return;
  const parent = stem === "iter-prototype", pair = kind === "entries" && !parent;
  return {path,kind,parent,pair,big:!!family,profile:pair ? "typedIterPair" : "typedIterCore"};
}

export const typedIterProfile = path => scenario(path)?.profile;

export function typedIterMetadata(row,profile) {
  const info = scenario(row.path);
  assert.ok(info && info.profile === profile,row.path);
  const features = [...(info.big ? ["BigInt"] : []),...(info.parent ? ["Symbol.iterator"] : []),"TypedArray"];
  const includes = info.pair ? ["testTypedArray.js","compareArray.js"] : ["testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedIterPlan(row,source,harness,profile) {
  const {path} = row;
  typedIterMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const info = scenario(path);
  return ctx => observe(ctx,info);
}

// Monitor only the second realm. The original next still runs with the
// native iterator as its receiver. No extra step or typed iteration.
function observe(ctx,{path,kind,big,parent,pair}) {
  const name = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const roster = factoryRoster(ctx,big);
  const proto = Object.getPrototypeOf(ctx.Uint8Array.prototype);
  const holder = Object.getPrototypeOf(ctx.Array.of()[ctx.Symbol.iterator]());
  const expected = big ? [0n,42n,64n] : [0,42,64];
  const fresh = new Set();
  let calls = 0, cursor = 0, current;

  function allocate(obj,ctor) {
    assert.equal(Object.getPrototypeOf(obj),ctor,path);
    assert.ok(!fresh.has(obj),path);
    fresh.add(obj);
  }
  function advance(fn,self,args) {
    assert.equal(current.phase,"open",path);
    assert.equal(self,current.iterator,path);
    assert.equal(args.length,0,path);
    const i = current.count++;
    assert.ok(i <= expected.length,path);
    const done = i === expected.length;
    const result = Reflect.apply(fn,self,args);
    allocate(result,ctx.Object.prototype);
    assert.deepEqual(Object.keys(result),["value","done"],path);
    assert.equal(result.done,done,path);
    if (pair && !done) {
      allocate(result.value,ctx.Array.prototype);
      assert.ok(Array.isArray(result.value),path);
      assert.deepEqual(Array.from(result.value),[i,expected[i]],path);
    } else {
      assert.equal(result.value,done ? undefined : kind === "keys" ? i : expected[i],path);
    }
    current.result = result;
    current.phase = pair && !done ? "pair" : "value";
    return result;
  }

  proto[kind] = new Proxy(proto[kind],{
    apply(fn,self,args) {
      assert.equal(current.phase,"ready",path);
      assert.equal(args.length,0,path);
      assert.equal(Object.getPrototypeOf(self),current.ctor.prototype,path);
      assert.equal(self.length,expected.length,path);
      expected.forEach((v,i) => assert.equal(self[i],v,path));
      const it = Reflect.apply(fn,self,args);
      allocate(it,holder);
      assert.equal(it.next,holder.next,path);
      current.iterator = it;
      if (!parent) Object.defineProperty(it,"next",{value:new Proxy(it.next,{apply:advance})});
      current.phase = parent ? "parent" : "open";
      return it;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(args.length,2,path);
      if (current.phase === "parent") {
        assert.equal(args[0],holder,path);
        assert.equal(args[1],holder,path);
        current.phase = "done";
      } else {
        const field = current.phase;
        assert.ok(field === "value" || field === "doneFlag",path);
        const value = current.result[field === "value" ? "value" : "done"];
        assert.equal(args[0],value,path);
        assert.equal(args[1],value,path);
        current.phase = field === "value" ? "doneFlag" : value ? "done" : "open";
      }
      return Reflect.apply(fn,self,args);
    }
  });
  if (pair) ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      assert.equal(current.phase,"pair",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],current.result.value,path);
      assert.deepEqual(Array.from(args[1]),Array.from(current.result.value),path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      current.phase = "doneFlag";
      return result;
    }
  });
  ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,1,path);
      if (parent) assert.equal(ctx.ArrayIteratorProto,holder,path);
      const visit = new Proxy(args[0],{
        apply(body,receiver,[ctor,factory]) {
          const row = roster[cursor++];
          assert.equal(ctor,row.ctor,path);
          assert.equal(factory.name,row.name,path);
          current = {phase:"new",count:0,ctor};
          const make = new Proxy(factory,{
            apply(target,that,input) {
              assert.equal(current.phase,"new",path);
              assert.equal(input.length,1,path);
              assert.deepEqual(Array.from(input[0]),expected,path);
              const result = Reflect.apply(target,that,input);
              current.phase = "ready";
              return result;
            }
          });
          const value = Reflect.apply(body,receiver,[ctor,make]);
          assert.equal(current.phase,"done",path);
          assert.equal(current.count,parent ? 0 : expected.length+1,path);
          current = undefined;
          return value;
        }
      });
      return Reflect.apply(fn,self,[visit]);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,cursor],[1,roster.length],path);
  };
}
