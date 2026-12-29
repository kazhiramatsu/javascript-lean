import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);

const directory = /^test\/built-ins\/TypedArray\/prototype\/with\/(BigInt\/early-type-coercion-bigint|early-type-coercion)\.js$/;
export const typedWithEditProfile = path => directory.test(path) ? "typedWithEdit" : undefined;

export function typedWithEditMetadata(row,profile) {
  assert.ok(profile && profile === typedWithEditProfile(row.path),row.path);
  const family = row.path.includes("/BigInt/") ? ["BigInt"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[...family,"TypedArray","change-array-by-copy"],
      ["testTypedArray.js","compareArray.js"],Array.from(helpers.keys())],row.path);
}

export function typedWithEditPlan(row,source,harness,profile) {
  typedWithEditMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  return ctx => observe(ctx,row.path,row.path.includes("/BigInt/"));
}

function observe(ctx,path,big) {
  const roster = factoryRoster(ctx,big,false,true);
  const proto = ctx.TypedArray.prototype;
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const cells = a => big ? a.map(BigInt) : a;
  const initial = cells([0,1,2]), edited = cells([3,1,2]), copied = cells([3,4,2]);
  const fresh = new Set();
  let calls = 0, cursor = 0, active;
  proto.with = new Proxy(proto.with,{
    apply(fn,self,args) {
      assert.ok(active?.made && !active.called,path);
      active.called = true;
      assert.equal(args.length,2,path);
      assert.equal(args[0],1,path);
      assert.equal(Object.getPrototypeOf(self),active.ctor.prototype,path);
      assert.deepEqual(Array.from(self),initial,path);
      const v = args[1];
      let count = 0;
      v.valueOf = new Proxy(v.valueOf,{
        apply(method,receiver,argv) {
          assert.equal(++count,1,path);
          assert.equal(receiver,v,path);
          assert.equal(argv.length,0,path);
          assert.deepEqual(Array.from(self),initial,path);
          const value = Reflect.apply(method,receiver,argv);
          assert.equal(value,copied[1],path);
          assert.deepEqual(Array.from(self),edited,path);
          return value;
        }
      });
      const out = Reflect.apply(fn,self,args);
      assert.equal(count,1,path);
      assert.equal(Object.getPrototypeOf(out),active.ctor.prototype,path);
      for (const item of [self,out,self.buffer,out.buffer]) {
        assert.ok(!fresh.has(item),path);
        fresh.add(item);
      }
      assert.equal(out.byteOffset,0,path);
      assert.equal(out.buffer.byteLength,copied.length*active.ctor.BYTES_PER_ELEMENT,path);
      assert.deepEqual(Array.from(self),edited,path);
      assert.deepEqual(Array.from(out),copied,path);
      return out;
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(args.length,4,path);
      assert.deepEqual([args[1],args[2],Array.from(args[3])],[null,null,["immutable"]],path);
      args[0] = new Proxy(args[0],{
        apply(body,that,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          active = {made:false,called:false,ctor:row.ctor};
          const factory = new Proxy(pair[1],{
            apply(make,receiver,input) {
              assert.ok(!active.made,path);
              assert.equal(input.length,1,path);
              assert.ok(Array.isArray(input[0]),path);
              assert.deepEqual(Array.from(input[0]),initial,path);
              active.made = true;
              return Reflect.apply(make,receiver,input);
            }
          });
          const result = Reflect.apply(body,that,[pair[0],factory]);
          assert.ok(active.called,path);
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
