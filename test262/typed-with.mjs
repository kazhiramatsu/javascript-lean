import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/with\/([a-z-]+)\.js$/;
const index = Symbol(), value = Symbol();
const scripts = new Map([
  ["index-casted-to-number",["Values",[0,4,16],[[1.2,7,1],["1",3,1],["-1",5,2],[NaN,2,0],["dog",33,0]]]],
  ["index-negative",["Values",[0,1,2],[[-1,4,2],[-3,4,0],[-0,4,0]]]],
  ["order-of-evaluation",["Values",1,[[index,value,0]]]],
  ["negative-fractional-index-truncated-to-zero",["Calls",1,[[-0.5,123,0]]]],
  ["index-throw-completion",["Calls",1,[[index,value,null]]]],
  ["value-throw-completion",["Calls",1,[[100,value,null],[-100,value,null]]]],
]);

function script(path) {
  return scripts.get(directory.exec(path)?.[1]);
}

export function typedWithProfile(path) {
  const row = script(path);
  return row && "typedWith" + row[0];
}

export function typedWithMetadata(row,profile) {
  assert.ok(profile && profile === typedWithProfile(row.path),row.path);
  const includes = profile === "typedWithValues" ? ["testTypedArray.js","compareArray.js"] : ["testTypedArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],["TypedArray","change-array-by-copy"],
      includes,["assert.js","sta.js",...includes]],row.path);
}

export function typedWithPlan(row,source,harness,profile) {
  typedWithMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const [,raw,requests] = script(row.path);
  return ctx => observe(ctx,row.path,raw,requests);
}

// Install only in the second realm. The first executes the untouched source.
function observe(ctx,path,raw,requests) {
  const roster = factoryRoster(ctx,false);
  const proto = ctx.TypedArray.prototype;
  const fresh = new Set();
  const source = raw === 1 ? [0] : raw;
  let calls = 0, cursor = 0, active;
  function operand(key,expected,actual) {
    if (expected !== key) {
      assert.equal(actual,expected,path);
      return;
    }
    assert.equal(typeof actual,"object",path);
    if (active.hooks.has(key)) {
      assert.equal(actual,active.hooks.get(key),path);
      return;
    }
    active.hooks.set(key,actual);
    actual.valueOf = new Proxy(actual.valueOf,{
      apply(fn,self,args) {
        active.log.push(key);
        assert.equal(actual,self,path);
        assert.equal(args.length,0,path);
        let out;
        try {
          out = Reflect.apply(fn,self,args);
        } catch (error) {
          assert.equal(Object.getPrototypeOf(error),ctx.MyError.prototype,path);
          assert.ok(!fresh.has(error),path);
          fresh.add(error);
          active.error = error;
          throw error;
        }
        assert.equal(out,0,path);
        return out;
      }
    });
  }
  proto.with = new Proxy(proto.with,{
    apply(fn,self,args) {
      assert.ok(active?.made && active.calls < requests.length,path);
      assert.equal(args.length,2,path);
      if (!active.calls) {
        assert.equal(Object.getPrototypeOf(self),active.ctor.prototype,path);
        assert.ok(!fresh.has(self) && !fresh.has(self.buffer),path);
        fresh.add(self);
        fresh.add(self.buffer);
        active.receiver = self;
      }
      assert.equal(self,active.receiver,path);
      assert.deepEqual(Array.from(self),source,path);
      const [i,v,k] = requests[active.calls++];
      operand(index,i,args[0]);
      operand(value,v,args[1]);
      active.log = [];
      active.error = undefined;
      if (k === null) {
        try {
          Reflect.apply(fn,self,args);
        } catch (error) {
          assert.deepEqual(active.log,[i === index ? index : value],path);
          assert.ok(active.error && active.error === error,path);
          assert.deepEqual(Array.from(self),source,path);
          throw error;
        }
        assert.fail(path);
      }
      const out = Reflect.apply(fn,self,args);
      assert.deepEqual(active.log,i === index ? [index,value] : [],path);
      assert.equal(active.error,undefined,path);
      assert.deepEqual(Array.from(self),source,path);
      assert.equal(Object.getPrototypeOf(out),active.ctor.prototype,path);
      assert.ok(!fresh.has(out) && !fresh.has(out.buffer),path);
      fresh.add(out);
      fresh.add(out.buffer);
      assert.equal(out.byteOffset,0,path);
      assert.equal(out.buffer.byteLength,source.length*active.ctor.BYTES_PER_ELEMENT,path);
      const expected = [...source];
      expected[k] = v === value ? 0 : v;
      assert.deepEqual(Array.from(out),expected,path);
      return out;
    }
  });
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(args.length,1,path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {calls:0,made:false,ctor:row.ctor,hooks:new Map()};
          const factory = new Proxy(pair[1],{
            apply(make,receiver,input) {
              assert.ok(!active.made,path);
              assert.equal(input.length,1,path);
              if (raw === 1) assert.equal(input[0],1,path);
              else {
                assert.ok(Array.isArray(input[0]),path);
                assert.deepEqual(Array.from(input[0]),raw,path);
              }
              active.made = true;
              return Reflect.apply(make,receiver,input);
            }
          });
          const result = Reflect.apply(body,that,[pair[0],factory]);
          assert.ok(active.made,path);
          assert.equal(active.calls,requests.length,path);
          assert.deepEqual(Array.from(active.receiver),source,path);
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
