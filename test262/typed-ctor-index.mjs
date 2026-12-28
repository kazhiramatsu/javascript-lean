import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);


const paths = /^test\/built-ins\/TypedArrayConstructors\/ctors(-bigint)?\/(buffer-arg|length-arg)\/toindex-(length|bytelength|byteoffset)(-sab)?\.js$/;
function description(path) {
  const [,family,input,name,sab] = paths.exec(path) ?? [];
  const count = name === "length";
  if (!name || count !== (input === "length-arg") || (count && sab)) return;
  return {path,count,big:!!family,shared:!!sab,offset:name === "byteoffset"};
}

export const typedCtorIndexProfile = path => description(path) ? "typedCtorIndex" : undefined;

export function typedCtorIndexMetadata(row,profile = "typedCtorIndex") {
  const {path} = row;
  assert.equal(profile,"typedCtorIndex",path);
  assert.equal(typedCtorIndexProfile(path),profile,path);
  const {big,shared} = description(path);
  const features = [...(big ? ["BigInt"] : []),...(shared ? ["SharedArrayBuffer"] : []),"TypedArray"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,["testTypedArray.js"],[...helpers.keys()]],path);
}

function traceHooks(ctx,info,active) {
  const {path,offset} = info;
  const value = offset ? 8 : 1;
  for (const [owner,method,object] of [[ctx.obj1,"valueOf",ctx.obj1],
      [ctx.Object.prototype,"valueOf",ctx.obj2],[ctx.obj2,"toString",ctx.obj2]]) {
    const desc = Object.getOwnPropertyDescriptor(owner,method);
    const inherited = owner === ctx.Object.prototype;
    const wrapper = new Proxy(desc.value,{
      apply(fn,self,args) {
        const result = Reflect.apply(fn,self,args);
        if (self === object) {
          const s = active();
          assert.equal(s.row[0],object,path);
          assert.equal(args.length,0,path);
          assert.equal(result,inherited ? object : value,path);
          s.hooks.push(method);
        } else assert.ok(inherited,path);
        return result;
      }
    });
    Object.defineProperty(owner,method,{...desc,value:wrapper});
  }
}

function table(ctx,info,active) {
  const {path,count,offset,shared} = info;
  const rows = ctx.items;
  assert.equal(Object.getPrototypeOf(rows),ctx.Array.prototype,path);
  assert.equal(rows.length,count ? 15 : 16,path);
  if (!count) {
    assert.equal(ctx.buffer.byteLength,16,path);
    assert.equal(Object.getPrototypeOf(ctx.buffer),(shared ? ctx.SharedArrayBuffer : ctx.ArrayBuffer).prototype,path);
    assert.notEqual(ctx.obj1,ctx.obj2,path);
    assert.equal(rows[1][0],ctx.obj1,path);
    assert.equal(rows[2][0],ctx.obj2,path);
    traceHooks(ctx,info,active);
  }
  rows.forEach = new Proxy(rows.forEach,{
    apply(fn,self,args) {
      const state = active();
      assert.equal(state.loops++,0,path);
      assert.equal(self,rows,path);
      assert.equal(args.length,1,path);
      const check = new Proxy(args[0],{
        apply(body,receiver,xs) {
          const [row,i,source] = xs;
          assert.equal(receiver,undefined,path);
          assert.equal(xs.length,3,path);
          assert.equal(i,state.calls++,path);
          assert.equal(source,rows,path);
          assert.equal(row,rows[i],path);
          assert.equal(row.length,3,path);
          const [x,n,label] = row;
          assert.equal(typeof label,"string",path);
          const object = x !== null && typeof x === "object";
          const expected = object ? (offset ? 8 : 1) : Math.trunc(Number(x)) || 0;
          assert.equal(n,expected,path);
          state.row = row;
          state.hooks = [];
          const result = Reflect.apply(body,receiver,xs);
          assert.equal(result,undefined,path);
          assert.deepEqual(state.hooks,object ?
            (x === ctx.obj1 ? ["valueOf"] : ["valueOf","toString"]) : [],path);
          assert.equal(state.views,state.calls,path);
          state.row = undefined;
          return result;
        }
      });
      const value = Reflect.apply(fn,self,[check]);
      assert.equal(value,undefined,path);
      assert.equal(state.calls,rows.length,path);
      return value;
    }
  });
}

// Preserve the actual constructor for identity assertions. At the
// observed prototype query the argument and resulting geometry remain
// available together, without triggering another user conversion.
function install(ctx,info,active) {
  const {path,count,offset} = info;
  const seen = new Set(), backings = new Set();
  ctx.Object.getPrototypeOf = new Proxy(ctx.Object.getPrototypeOf,{
    apply(fn,self,args) {
      const state = active();
      const {row,C} = state;
      assert.equal(args.length,1,path);
      const view = args[0], bytes = C.BYTES_PER_ELEMENT;
      assert.equal(view.constructor,C,path);
      assert.ok(!seen.has(view),path);
      seen.add(view);
      if (!row) assert.ok(offset && bytes === 1,path);
      const expected = row ? row[1] : 1;
      const size = offset ? (16-expected)/bytes : expected;
      assert.equal(view.byteOffset,offset ? expected : 0,path);
      assert.equal(view.byteLength,size*bytes,path);
      assert.equal(view.length,size,path);
      if (count) {
        assert.equal(Object.getPrototypeOf(view.buffer),ctx.ArrayBuffer.prototype,path);
        assert.equal(view.buffer.byteLength,view.byteLength,path);
        assert.ok(!backings.has(view.buffer),path);
        backings.add(view.buffer);
      } else assert.equal(view.buffer,ctx.buffer,path);
      const prototype = Reflect.apply(fn,self,args);
      assert.equal(prototype,C.prototype,path);
      state.views++;
      return prototype;
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      const state = active();
      assert.ok(offset && !state.row && state.C.BYTES_PER_ELEMENT > 1,path);
      assert.equal(args[0],ctx.RangeError,path);
      const wrapped = new Proxy(args[1],{
        apply(body,receiver,xs) {
          try { return Reflect.apply(body,receiver,xs); }
          catch (e) {
            assert.equal(e.constructor,ctx.RangeError,path);
            state.errors++;
            throw e;
          }
        }
      });
      return Reflect.apply(fn,self,[args[0],wrapped,...args.slice(2)]);
    }
  });
}

export function typedCtorIndexPlan(row,source,harness,profile) {
  typedCtorIndexMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const info = description(path);
  const {big,offset} = info;
  return ctx => {
    const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
    const roster = factoryRoster(ctx,big,true);
    let invoked = 0, visits = 0, current;
    ctx[helper] = new Proxy(ctx[helper],{
      apply(fn,self,args) {
        assert.equal(invoked++,0,path);
        assert.equal(args.length,3,path);
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
        table(ctx,info,() => current);
        install(ctx,info,() => current);
        const callback = new Proxy(args[0],{
          apply(body,receiver,pair) {
            const [C,make] = pair;
            const item = roster[visits++];
            assert.equal(pair.length,2,path);
            assert.equal(C,item.ctor,path);
            assert.equal(make.name,item.name,path);
            const s = current = {C,loops:0,calls:0,views:0,errors:0};
            const result = Reflect.apply(body,receiver,pair);
            const ok = offset && C.BYTES_PER_ELEMENT === 1;
            assert.deepEqual([s.loops,s.views,s.errors],
              [1,ctx.items.length + Number(ok),Number(offset && !ok)],path);
            current = undefined;
            return result;
          }
        });
        return Reflect.apply(fn,self,[callback,...args.slice(1)]);
      }
    });
    return completion => {
      assert.equal(completion,undefined,path);
      assert.deepEqual([invoked,visits],[1,roster.length],path);
    };
  };
}
