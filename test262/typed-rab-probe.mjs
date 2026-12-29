import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { constructors, verifyResizeHelpers } from "./for-of-resize.mjs";
import { factoryRoster } from "./typed-callback.mjs";
import { Script } from "node:vm";
import { observeFloats, observeSearch } from "./resize-search.mjs";

const root = "test/built-ins/TypedArray/prototype/";
const probes = /^(?:includes\/coerced-searchelement-fromindex-resize|indexOf\/coerced-searchelement-fromindex-(?:grow|shrink)|lastIndexOf\/coerced-position-(?:grow|shrink))\.js$/;
const helper = /^includes\/search-undefined-after-shrinking-buffer(?:-index-is-oob)?\.js$/;
const direct = /^includes\/index-compared-against-initial-length(?:-out-of-bounds)?\.js$/;

export function typedRABProbeProfile(path) {
  if (!path.startsWith(root)) return;
  const relative = path.slice(root.length);
  if (/^(?:includes|indexOf|lastIndexOf)\/resizable-buffer-special-float-values\.js$/.test(relative))
    return "typedRABFloat";
  if (relative === "lastIndexOf/negative-index-and-resize-to-smaller.js") return "typedRABBackward";
  if (probes.test(relative)) return "typedRABProbe";
  if (helper.test(relative)) return "typedRABProbeHelpers";
  if (direct.test(relative)) return "typedRABProbeDirect";
}

export function typedRABProbeMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && profile === typedRABProbeProfile(path),path);
  const full = profile === "typedRABProbe" || profile === "typedRABFloat";
  const includes = full ? ["resizableArrayBufferUtils.js"] :
    ["typedRABProbeHelpers","typedRABBackward"].includes(profile) ? ["testTypedArray.js"] : [];
  const features = full ? ["resizable-arraybuffer"] : ["TypedArray","resizable-arraybuffer"];
  if (profile === "typedRABFloat" || (full && path.includes("/includes/"))) features.push("Array.prototype.includes");
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],features,includes,["assert.js","sta.js",...includes]],path);
}

// The direct scripts use bytes. Helper callbacks use a single element
// and specifically select makePassthrough. Shrinking to zero is inside
// valueOf, so even a start index beyond the captured length must resize.
function single(ctx,path,helper) {
  const roster = helper ? factoryRoster(ctx,false,true) : [{ctor:ctx.Int8Array}];
  const proto = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const ab = ctx.ArrayBuffer.prototype;
  const offset = path.endsWith("-out-of-bounds.js") ? 1 : 0;
  const position = helper ? (path.endsWith("-index-is-oob.js") ? 1 : 0) : 10;
  const expected = position === 0;
  const length = helper ? 1 : 4-offset;
  const assertions = helper ? [length,expected,0] : [length,0,expected];
  let visited = 0, calls = 0, comparisons = 0, active;
  const seen = new Set();
  if (helper) {
    ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
      apply(fn,self,args) {
        assert.equal(args.length,3,path);
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
        const callback = new Proxy(args[0],{
          apply(step,that,values) {
            assert.equal(visited,calls,path);
            const item = roster[visited++];
            assert.ok(item,path);
            assert.equal(values.length,2,path);
            assert.equal(values[0],item.ctor,path);
            assert.equal(values[1].name,item.name,path);
            const result = Reflect.apply(step,that,values);
            assert.equal(calls,visited,path);
            assert.equal(comparisons,3*calls,path);
            return result;
          },
        });
        return Reflect.apply(fn,self,[callback,args[1],args[2]]);
      },
    });
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(active,undefined,path);
      assert.equal(args.length,2,path);
      assert.equal(calls,Math.floor((comparisons+2)/3),path);
      const wanted = assertions[comparisons++ % 3];
      assert.equal(args[0],wanted,path);
      assert.equal(args[1],wanted,path);
      return Reflect.apply(fn,self,args);
    },
  });
  ab.resize = new Proxy(ab.resize,{
    apply(fn,self,args) {
      assert.ok(active?.inside && !active.changed,path);
      assert.equal(self,active.buffer,path);
      assert.deepEqual(Array.from(args),[0],path);
      active.changed = true;
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      assert.equal(self.byteLength,0,path);
      return out;
    },
  });
  proto.includes = new Proxy(proto.includes,{
    apply(fn,self,args) {
      assert.equal(comparisons,3*calls+1,path);
      assert.equal(active,undefined,path);
      const C = roster[calls++]?.ctor;
      assert.ok(C && self.constructor === C,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],undefined,path);
      assert.equal(self.length,length,path);
      assert.equal(self.byteOffset,offset,path);
      const buffer = self.buffer;
      assert.ok(!seen.has(buffer),path);
      seen.add(buffer);
      assert.equal(buffer.resizable,true,path);
      assert.equal(buffer.byteLength,helper ? C.BYTES_PER_ELEMENT : 4,path);
      assert.equal(buffer.maxByteLength,helper ? C.BYTES_PER_ELEMENT : 20,path);
      const value = args[1];
      active = {buffer,inside:false,changed:false,called:false};
      value.valueOf = new Proxy(value.valueOf,{
        apply(convert,receiver,params) {
          assert.equal(receiver,value,path);
          assert.equal(params.length,0,path);
          assert.ok(!active.called,path);
          active.called = active.inside = true;
          const result = Reflect.apply(convert,receiver,params);
          active.inside = false;
          assert.equal(result,position,path);
          assert.ok(active.changed,path);
          return result;
        },
      });
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,expected,path);
      assert.ok(active.called && active.changed && !active.inside,path);
      active = undefined;
      assert.equal(self.buffer,buffer,path);
      assert.equal(self.length,0,path);
      assert.equal(self.byteOffset,0,path);
      return result;
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(active,undefined,path);
    assert.equal(comparisons,3*roster.length,path);
    assert.equal(calls,roster.length,path);
    if (helper) assert.equal(visited,roster.length,path);
  };
}

// A single view is filled and searched five times. The next round
// receives the prior three-element buffer. Only the first grow sees
// zero bytes. All five positions refer to the original window of four.
function backward(ctx,path) {
  const roster = factoryRoster(ctx,false,true);
  const methods = Object.getPrototypeOf(ctx.Int8Array.prototype);
  const ab = ctx.ArrayBuffer.prototype;
  const expected = [2,2,1,0,-1];
  const unique = new Set();
  let visited = 0, state;
  const advance = (from,to) => {
    assert.equal(state.phase,from,path);
    state.phase = to;
  };
  ctx.testWithTypedArrayConstructors = new Proxy(ctx.testWithTypedArrayConstructors,{
    apply(fn,self,args) {
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      args[0] = new Proxy(args[0],{
        apply(step,that,values) {
          const item = roster[visited++];
          assert.ok(item && !state,path);
          assert.equal(values.length,2,path);
          assert.equal(values[0],item.ctor,path);
          assert.equal(values[1].name,item.name,path);
          state = {ctor:item.ctor,width:item.ctor.BYTES_PER_ELEMENT,row:0,phase:"grow"};
          const out = Reflect.apply(step,that,values);
          assert.equal(state.phase,"grow",path);
          assert.equal(state.row,expected.length,path);
          state = undefined;
          return out;
        },
      });
      return Reflect.apply(fn,self,args);
    },
  });
  ab.resize = new Proxy(ab.resize,{
    apply(fn,self,args) {
      const grow = state.phase === "grow";
      if (grow && !state.row) {
        assert.ok(!unique.has(self),path);
        unique.add(self);
        state.buffer = self;
      }
      assert.equal(self,state.buffer,path);
      assert.equal(self.resizable,true,path);
      assert.equal(self.maxByteLength,4*state.width,path);
      assert.equal(self.byteLength,(grow ? state.row ? 3 : 0 : 4)*state.width,path);
      const count = grow ? 4 : 3;
      assert.deepEqual(Array.from(args),[count*state.width],path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      assert.equal(self.byteLength,count*state.width,path);
      if (grow) advance("grow","fill");
      else advance("converting","resized");
      return out;
    },
  });
  methods.fill = new Proxy(methods.fill,{
    apply(fn,self,args) {
      advance("fill","search");
      assert.deepEqual(Array.from(args),[123],path);
      if (!state.row) state.receiver = self;
      assert.equal(self,state.receiver,path);
      assert.equal(self.constructor,state.ctor,path);
      assert.equal(self.buffer,state.buffer,path);
      assert.deepEqual(Array.from(self),state.row ? [123,123,123,0] : [0,0,0,0],path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,self,path);
      assert.deepEqual(Array.from(self),[123,123,123,123],path);
      return out;
    },
  });
  methods.lastIndexOf = new Proxy(methods.lastIndexOf,{
    apply(fn,self,args) {
      advance("search","entered");
      assert.equal(self,state.receiver,path);
      assert.equal(self.length,4,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],123,path);
      const obj = args[1];
      assert.ok(!unique.has(obj),path);
      unique.add(obj);
      obj.valueOf = new Proxy(obj.valueOf,{
        apply(op,receiver,params) {
          advance("entered","converting");
          assert.equal(receiver,obj,path);
          assert.equal(params.length,0,path);
          const result = Reflect.apply(op,receiver,params);
          advance("resized","converted");
          assert.equal(result,-(state.row+1),path);
          return result;
        },
      });
      const out = Reflect.apply(fn,self,args);
      advance("converted","assert");
      assert.equal(out,expected[state.row],path);
      assert.deepEqual(Array.from(self),[123,123,123],path);
      return out;
    },
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      advance("assert","grow");
      const want = expected[state.row];
      assert.deepEqual(Array.from(args),[want,want,"For index " + -(state.row+1)],path);
      state.row++;
      return Reflect.apply(fn,self,args);
    },
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(visited,roster.length,path);
    assert.equal(unique.size,6*visited,path);
    assert.equal(state,undefined,path);
  };
}

const digests = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

export function typedRABProbePlan(row,source,harness,profile) {
  const {path} = row;
  typedRABProbeMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  if (profile === "typedRABFloat") {
    verifyResizeHelpers(row,harness,false);
    return ctx => observeFloats(ctx,path,constructors(ctx,path),
      Array.from(new Script("floatCtors").runInContext(ctx,{timeout:1000})),{typed:true});
  }
  if (profile === "typedRABProbe") {
    verifyResizeHelpers(row,harness,false);
    return ctx => observeSearch(ctx,path,constructors(ctx,path),{typed:true});
  }
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),digests.get(name),name);
  if (profile === "typedRABBackward") return ctx => backward(ctx,path);
  return ctx => single(ctx,path,profile === "typedRABProbeHelpers");
}
