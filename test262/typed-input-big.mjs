import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

const prefix = /^test\/built-ins\/TypedArrayConstructors\/ctors-bigint\/object-arg\/([^/]+)\.js$/;
const width = /^bigint-tobig(u?)int64$/;
const primitive = /^(boolean|null|number|string-nan|string|symbol|undefined)-tobigint$/;

export function inputBigProfile(path) {
  const stem = prefix.exec(path)?.[1];
  if (width.test(stem)) return "typedInputWidth";
  if (primitive.test(stem)) return "typedInputBig";
}

export function inputBigMetadata(row,profile) {
  const {path} = row;
  assert.ok(profile && inputBigProfile(path) === profile,path);
  const features = ["BigInt","TypedArray",...(path.endsWith("/symbol-tobigint.js") ? ["Symbol"] : [])];
  const includes = profile === "typedInputBig" ? ["testTypedArray.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,includes,["assert.js","sta.js",...includes]],path);
}

export function inputBigPlan(row,source,harness,profile) {
  const {path} = row;
  inputBigMetadata(row,profile);
  assert.equal(sha256(source),row.sha256,path);
  for (const name of row.harness) assert.equal(sha256(harness.get(name)),helpers.get(name),name);
  const stem = prefix.exec(path)[1];
  return ctx => profile === "typedInputWidth" ?
    direct(ctx,path,!!width.exec(stem)[1]) : iterate(ctx,path,primitive.exec(stem)[1]);
}

// Direct conversion includes the upper and lower signed boundaries.
// Reduce independently with integer arithmetic, without a typed-array oracle.
function direct(ctx,path,unsigned) {
  const name = unsigned ? "BigUint64Array" : "BigInt64Array";
  const modulus = 1n << 64n, half = modulus >> 1n;
  const vals = [modulus + 2n, half + 2n, 2n, 0n, -2n, -half - 2n, -modulus - 2n];
  const expected = vals.map(x => {
    const y = ((x % modulus) + modulus) % modulus;
    return !unsigned && y >= half ? y - modulus : y;
  });
  let result, checks = 0;
  const ctor = ctx[name];
  const wrapper = new Proxy(ctor,{
    construct(C,args,target) {
      assert.equal(result,undefined,path);
      assert.equal(target,wrapper,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],ctx.vals,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(args[0]),vals,path);
      result = Reflect.construct(C,args,C);
      assert.equal(Object.getPrototypeOf(result),C.prototype,path);
      assert.deepEqual(Array.from(result),expected,path);
      return result;
    }
  });
  ctx[name] = wrapper;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(ctx.typedArray,result,path);
      assert.ok(result && checks < expected.length,path);
      const x = expected[checks++];
      assert.deepEqual([args[0],args[1]],[x,x],path);
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(checks,expected.length,path);
    assert.deepEqual(Array.from(ctx.vals),vals,path);
  };
}

function sequence(ctx,kind) {
  const success = input => ({input, output:[0n,1n]});
  const denied = x => ({input:[x],error:ctx.TypeError});
  const invalid = x => ({input:[x],error:ctx.SyntaxError});
  switch (kind) {
    case "boolean": return [success([false,true])];
    case "null": return [denied(null)];
    case "undefined": return [denied(undefined)];
    case "symbol":
      assert.equal(typeof ctx.s,"symbol");
      return [denied(ctx.s)];
    case "number":
      return [denied(1),{...denied(undefined),power:true},
        ...[0,-0,Infinity,-Infinity,NaN].map(denied)];
    case "string": return [success(["","1"]),...["1n","Infinity","1.1","1e7"].map(invalid)];
    case "string-nan": return [invalid("definately not a number")];
    default: assert.fail(kind);
  }
}

function iterate(ctx,path,kind) {
  const roster = factoryRoster(ctx,true);
  let calls = 0, cursor = 0, current;
  function phase(old,next) {
    assert.equal(current.phase,old,path);
    current.phase = next;
  }
  function caught(error,inner) {
    assert.ok(current.item.error,path);
    assert.equal(current.buffer,inner,path);
    assert.equal(error.constructor,current.item.error,path);
    phase(inner ? "making" : "constructing","abrupt");
    throw error;
  }
  function maker(raw) {
    return new Proxy(raw,{
      apply(fn,self,args) {
        const {item,buffer} = current;
        phase(item.error ? "guarded" : "ready","making");
        assert.equal(args.length,1,path);
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(args[0]),item.input,path);
        assert.equal(!!current.pow,!!item.power,path);
        try {
          current.arg = Reflect.apply(fn,self,args);
        } catch (error) {
          return caught(error,true);
        }
        if (buffer) {
          assert.equal(Object.getPrototypeOf(current.arg),ctx.ArrayBuffer.prototype,path);
          assert.equal(current.arg.byteLength,item.output.length*8,path);
        }
        phase("making","made");
        return current.arg;
      }
    });
  }
  function wrapper(C) {
    const proxy = new Proxy(C,{
      construct(target,args,newTarget) {
        phase("made","constructing");
        assert.equal(newTarget,proxy,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],current.arg,path);
        let out;
        try {
          out = Reflect.construct(target,args,target);
        } catch (error) {
          return caught(error,false);
        }
        assert.ok(current.item.output,path);
        assert.equal(Object.getPrototypeOf(out),target.prototype,path);
        if (current.buffer) assert.equal(out.buffer,current.arg,path);
        assert.deepEqual(Array.from(out),current.item.output,path);
        phase("constructing","returned");
        return out;
      }
    });
    return proxy;
  }
  if (kind === "number") ctx.Math.pow = new Proxy(ctx.Math.pow,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Math,path);
      assert.deepEqual([...args],[2,63],path);
      assert.equal(current.phase,"guarded",path);
      assert.equal(current.item.power,true,path);
      assert.equal(current.pow++,0,path);
      const value = Reflect.apply(fn,self,args);
      assert.equal(typeof value,"number",path);
      current.item.input[0] = value;
      return value;
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.ok(current.item.error,path);
      assert.equal(args[0],current.item.error,path);
      phase("ready","guarded");
      const result = Reflect.apply(fn,self,args);
      phase("abrupt","ready");
      current.next();
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(current.phase,"returned",path);
      const {output} = current.item;
      const x = output[current.checks++];
      assert.deepEqual([args[0],args[1]],[x,x],path);
      const result = Reflect.apply(fn,self,args);
      if (current.checks === output.length) {
        phase("returned","ready");
        current.next();
      }
      return result;
    }
  });
  const name = "testWithBigIntTypedArrayConstructors";
  ctx[name] = new Proxy(ctx[name],{
    apply(fn,self,args) {
      assert.equal(calls++,0,path);
      assert.equal(args.length,1,path);
      const visit = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const row = roster[cursor++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],row.ctor,path);
          assert.equal(pair[1].name,row.name,path);
          const plan = sequence(ctx,kind);
          let index = 0;
          current = {phase:"ready",buffer:row.name.endsWith("ArrayBuffer"),
            next() { this.item = plan[index++]; this.pow = this.checks = 0; }};
          current.next();
          const result = Reflect.apply(body,receiver,[wrapper(pair[0]),maker(pair[1])]);
          assert.deepEqual([index,current.item,current.phase],[plan.length+1,undefined,"ready"],path);
          current = undefined;
          return result;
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
