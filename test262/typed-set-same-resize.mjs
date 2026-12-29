import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);


const root = "test/built-ins/TypedArray/prototype/set/";
const name = "typedarray-arg-set-values-same-buffer-same-type-resized.js";
const ordinary = root + name;
const diagnostic = root + "BigInt/" + name;
const hashes = new Map([
  [ordinary,"bc5e08ca2b7090a01b67d3c3087e579d0a47d504d40b3deff327104a8bb64b3d"],
  [diagnostic,"72bc9da5d86279777992d2f73077eb1ec6cc34c77bb6f8a5f3ccda872835c0d1"],
]);

export const typedSetSameGrowMessage = "following grow (Testing with BigInt64Array and makePassthrough.)";

export function typedSetSameResizeProfile(path) {
  if (path === ordinary) return "typedSetSameResize";
}

function metadata(row,profile,big) {
  assert.equal(profile,big ? "typedSetSameGrow" : "typedSetSameResize",row.path);
  assert.equal(row.path,big ? diagnostic : ordinary);
  const features = [...big ? ["BigInt"] : [],"TypedArray","resizable-arraybuffer"];
  const includes = ["testTypedArray.js","compareArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],row.path);
  assert.equal(row.sha256,hashes.get(row.path),row.path);
}

export function typedSetSameResizeMetadata(row,profile) {
  metadata(row,profile,false);
}

export function validateTypedSetSameGrow(row,profile) {
  metadata(row,profile,true);
}

function pin(row,source,harness) {
  assert.equal(sha256(source),row.sha256,row.path);
  for (const file of row.harness) assert.equal(sha256(harness.get(file)),helpers.get(file),file);
}

export function typedSetSameResizePlan(row,source,harness,profile) {
  typedSetSameResizeMetadata(row,profile);
  pin(row,source,harness);
  return ctx => observe(ctx,row.path,false);
}

function failure(ctx,err,text) {
  assert.equal(Object.getPrototypeOf(err),ctx.Test262Error.prototype);
  assert.equal(err.constructor,ctx.Test262Error);
  assert.equal(err.message,text);
}

// A refusal is a control in an independent realm. No original result
// is replaced. Using "live" requires the first real allocation to grow.
function observe(ctx,path,big,policy = "natural") {
  const roster = factoryRoster(ctx,big,true);
  const helper = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  const value = big ? BigInt : Number;
  const start = [10,20,30,40].map(value);
  const bytes = buffer => Array.from(new ctx.Uint8Array(buffer));
  const bad = big && policy === "denyGrow";
  let calls = 0, seen = 0, headers = 0, s, caught;
  function both() {
    for (const v of [s.source,s.target]) {
      assert.equal(v.buffer,s.ab,path);
      assert.equal(v.byteOffset,0,path);
      assert.equal(v.length,s.values.length,path);
      assert.deepEqual(Array.from(v),s.values,path);
    }
    assert.equal(s.ab.byteLength,s.width*s.values.length,path);
  }
  function ctor(C) {
    const proxy = new Proxy(C,{
      construct(fn,args,newTarget) {
        assert.equal(newTarget,proxy,path);
        assert.equal(args.length,1,path);
        const ab = args[0];
        assert.equal(Object.getPrototypeOf(ab),ctx.ArrayBuffer.prototype,path);
        assert.ok(ab.resizable,path);
        assert.equal(ab.byteLength,s.width*4,path);
        assert.equal(ab.maxByteLength,s.width*5,path);
        assert.deepEqual(bytes(ab),Array(s.width*4).fill(0),path);
        const v = Reflect.construct(fn,args,fn);
        assert.equal(Object.getPrototypeOf(v),C.prototype,path);
        assert.equal(v.buffer,ab,path);
        assert.equal(v.byteOffset,0,path);
        assert.equal(v.length,4,path);
        if (s.phase === "source") {
          s.ab = ab;
          s.source = v;
          s.phase = "target";
        } else {
          assert.equal(s.phase,"target",path);
          assert.equal(ab,s.ab,path);
          assert.notEqual(v,s.source,path);
          s.target = v;
          s.phase = "resize";
        }
        return v;
      }
    });
    return proxy;
  }
  ctx.ArrayBuffer.prototype.resize = new Proxy(ctx.ArrayBuffer.prototype.resize,{
    apply(fn,self,args) {
      assert.equal(s.phase,"resize",path);
      assert.equal(self,s.ab,path);
      both();
      const grow = s.index === 0;
      assert.deepEqual(Array.from(args),[(grow ? 5 : 3)*s.width],path);
      const saved = bytes(self);
      try {
        if (policy === (grow ? "denyGrow" : "denyShrink")) {
          throw new ctx.RangeError("controlled refusal");
        }
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
        s.values = grow ? [...s.values,value(0)] : s.values.slice(0,3);
        s.expected = s.values;
      } catch (error) {
        // Set the phase only after checking the exception, since the
        // source itself catches any error thrown inside this block.
        assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
        assert.deepEqual(bytes(self),saved,path);
        if (policy !== "natural") {
          assert.equal(policy,grow ? "denyGrow" : "denyShrink",path);
          assert.equal(error.message,"controlled refusal",path);
        }
        s.phase = "set";
        throw error;
      }
      both();
      s.phase = "set";
    }
  });
  ctx.TypedArray.prototype.set = new Proxy(ctx.TypedArray.prototype.set,{
    apply(fn,self,args) {
      assert.equal(s.phase,"set",path);
      assert.equal(self,s.target,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],s.source,path);
      both();
      const saved = bytes(s.ab);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      assert.deepEqual(bytes(s.ab),saved,path);
      both();
      s.phase = "compare";
      return result;
    }
  });
  ctx.assert._isSameValue = new Proxy(ctx.assert._isSameValue,{
    apply(fn,self,args) {
      const equal = Reflect.apply(fn,self,args);
      if (s?.phase === "element") {
        assert.deepEqual(Array.from(args),[s.expected[s.slot],s.values[s.slot]],path);
        assert.equal(equal,!bad,path);
        s.slot++;
      }
      return equal;
    }
  });
  ctx.compareArray = new Proxy(ctx.compareArray,{
    apply(fn,self,args) {
      assert.equal(s.phase,"compare",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],s.target,path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(args[1]),s.expected,path);
      s.slot = 0;
      s.phase = "element";
      const equal = Reflect.apply(fn,self,args);
      assert.equal(s.slot,bad ? 1 : s.expected.length,path);
      assert.equal(equal,!bad,path);
      s.phase = "assert";
      return equal;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(calls,0,path);
      assert.equal(++headers,1,path);
      assert.deepEqual(Array.from(args),["function","function","implements ArrayBuffer.prototype.resize"],path);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      assert.equal(s.phase,"assert",path);
      const message = s.index ? "following shrink" : "following grow";
      assert.deepEqual(Array.from(args),[!bad,message],path);
      try {
        const out = Reflect.apply(fn,self,args);
        assert.ok(!bad,path);
        s.phase = ++s.index === 1 ? "resize" : "done";
        return out;
      } catch (err) {
        assert.ok(bad,path);
        failure(ctx,err,message);
        caught = err;
        s.phase = "failed";
        throw err;
      }
    }
  });
  ctx[helper] = new Proxy(ctx[helper],{
    apply(fn,self,args) {
      assert.equal(headers,1,path);
      assert.equal(++calls,1,path);
      assert.equal(args.length,3,path);
      assert.equal(args[1],null,path);
      assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      args[0] = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[seen++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          s = {phase:"source",width:row.ctor.BYTES_PER_ELEMENT,index:0,
            values:start,expected:[10,20,30,40]};
          const out = Reflect.apply(body,receiver,[ctor(row.ctor),pair[1]]);
          assert.equal(s.phase,"done",path);
          assert.equal(s.index,2,path);
          s = undefined;
          return out;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.deepEqual([headers,calls,seen],[1,1,bad ? 1 : roster.length],path);
    if (bad) {
      assert.equal(s.phase,"failed",path);
      assert.equal(s.index,0,path);
      assert.equal(completion,caught,path);
      failure(ctx,caught,typedSetSameGrowMessage);
    } else {
      assert.equal(completion,undefined,path);
      assert.equal(s,undefined,path);
    }
  };
}

function fresh(row,harness) {
  const ctx = scriptContext();
  for (const name of row.harness) {
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  }
  return ctx;
}

export function observeTypedSetSameGrow({row,source,profile},harness) {
  validateTypedSetSameGrow(row,profile);
  pin(row,source,harness);
  for (const mode of row.modes) {
    const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(raw,{filename:row.path});
    const run = ctx => script.runInContext(ctx,{timeout:1000});
    assert.equal(run(fresh(row,harness)),undefined,row.path);
    for (const policy of ["live","denyShrink","denyGrow"]) {
      const ctx = fresh(row,harness);
      const check = observe(ctx,row.path,true,policy);
      if (policy === "denyGrow") {
        let error;
        try { run(ctx); } catch (e) { error = e; }
        failure(ctx,error,typedSetSameGrowMessage);
        check(error);
      } else {
        check(run(ctx));
      }
    }
  }
  return row.modes.length;
}
