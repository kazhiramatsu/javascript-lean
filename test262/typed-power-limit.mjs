import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { factoryRoster } from "./typed-callback.mjs";

const cases = new Map([
  ["test/built-ins/TypedArray/prototype/with/index-bigger-or-eq-than-length.js",{digest:"60e6236813dfb89e23b987db9542adf4ac2c95dcc16d41b21bf7916af4b825f2",kind:"above"}],
  ["test/built-ins/TypedArray/prototype/with/index-smaller-than-minus-length.js",{digest:"113b2ce2c860506e2c11cebf4bfdf04b5605b43500994f2388e266cc9ab0b3fb",kind:"below"}],
  ["test/built-ins/TypedArrayConstructors/ctors-bigint/object-arg/length-excessive-throws.js",{digest:"0b3c0d042a729843d6272b22e263499f00fdbbb9d1994f9f771b5eefffe91001",kind:"big"}],
  ["test/built-ins/TypedArrayConstructors/ctors/object-arg/length-excessive-throws.js",{digest:"d939b91fa8674e048f2ce1c62ec7774e33e87f4cdac3fc3eb14b16e58d257cbb",kind:"numeric"}],
]);
const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
]);

export const typedPowerLimitPaths = Array.from(cases.keys());
export function typedPowerLimitProfile(path) {
  if (cases.has(path)) return "typedPowerLimit";
}
export function validateTypedPowerLimit(row,profile) {
  const {path} = row;
  assert.equal(profile,"typedPowerLimit",path);
  assert.equal(profile,typedPowerLimitProfile(path),path);
  const {kind,digest} = cases.get(path);
  assert.equal(row.sha256,digest,path);
  const features = kind === "big" ? ["BigInt","TypedArray"] :
    kind === "numeric" ? ["TypedArray"] : ["TypedArray","change-array-by-copy"];
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],features,["testTypedArray.js"],
      Array.from(helpers.keys())],path);
}

const high = 9007199254740992;
const changed = 9007199254740994;
const upper = [3,10,changed,Infinity];
const lower = [-4,-10,-changed,-Infinity];
const input = [0,1,2];

function observe(ctx,path,kind) {
  const ctor = kind === "big" || kind === "numeric";
  const big = kind === "big";
  const roster = factoryRoster(ctx,big,ctor);
  const expected = ctor ? [high] : kind === "above" ? upper : lower;
  const key = big ? "testWithBigIntTypedArrayConstructors" : "testWithTypedArrayConstructors";
  let calls = 0, at = 0, raised = 0, powers = 0, current, throwing = false, captured;
  const errors = new Set(), buffers = new Set();
  function throws(fn) {
    assert.ok(throwing && !captured,path);
    try {
      fn();
    } catch (error) {
      assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
      assert.equal(error.constructor,ctx.RangeError,path);
      assert.ok(!errors.has(error),path);
      errors.add(error);
      captured = error;
      throw error;
    }
    assert.fail("expected RangeError in " + path);
  }
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.ok(current && !throwing && !captured,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.ok(current.index < expected.length,path);
      throwing = true;
      const result = Reflect.apply(fn,self,args);
      assert.ok(captured,path);
      captured = undefined;
      throwing = false;
      ++raised;
      ++current.index;
      return result;
    }
  });
  if (ctor) {
    ctx.Math.pow = new Proxy(ctx.Math.pow,{
      apply(fn,self,args) {
        assert.equal(++powers,1,path);
        assert.equal(calls,0,path);
        assert.equal(self,ctx.Math,path);
        assert.deepEqual(Array.from(args),[2,53],path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,high,path);
        return result;
      }
    });
  } else {
    const proto = ctx.TypedArray.prototype;
    proto.with = new Proxy(proto.with,{
      apply(fn,self,args) {
        assert.ok(current?.receiver,path);
        assert.equal(self,current.receiver,path);
        assert.deepEqual(Array.from(args),[expected[current.index],7],path);
        assert.deepEqual(Array.from(self),input,path);
        try {
          return throws(() => Reflect.apply(fn,self,args));
        } finally {
          assert.deepEqual(Array.from(self),input,path);
        }
      }
    });
  }
  function construct(C,args) {
    assert.equal(args.length,1,path);
    if (ctor) {
      const o = args[0];
      assert.equal(o,ctx.obj,path);
      assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(o),["length"],path);
      const desc = Object.getOwnPropertyDescriptor(o,"length");
      assert.deepEqual([desc.value,desc.writable,desc.enumerable,desc.configurable],
        [high,true,true,true],path);
      const seen = [];
      const proxy = new Proxy(o,{
        get(target,property,receiver) {
          seen.push(property);
          assert.equal(property,seen.length === 1 ? ctx.Symbol.iterator : "length",path);
          const value = Reflect.get(target,property,receiver);
          assert.equal(value,seen.length === 1 ? undefined : high,path);
          return value;
        }
      });
      // Only the original constructor expression runs. Never probe the
      // machine's memory budget or create a second backing store here.
      try {
        return throws(() => Reflect.construct(C,[proxy],C));
      } finally {
        assert.deepEqual(seen,[ctx.Symbol.iterator,"length"],path);
      }
    }
    assert.ok(!throwing && !current.receiver && current.made,path);
    assert.equal(args[0],current.input,path);
    const view = Reflect.construct(C,args,C);
    assert.equal(Object.getPrototypeOf(view),C.prototype,path);
    assert.deepEqual(Array.from(view),input,path);
    assert.ok(!buffers.has(view.buffer),path);
    buffers.add(view.buffer);
    current.receiver = view;
    return view;
  }
  ctx[key] = new Proxy(ctx[key],{
    apply(fn,self,args) {
      assert.equal(++calls,1,path);
      assert.equal(powers,ctor ? 1 : 0,path);
      assert.equal(args.length,ctor ? 3 : 1,path);
      if (ctor) {
        assert.equal(args[1],null,path);
        assert.deepEqual(Array.from(args[2]),["passthrough"],path);
      }
      args[0] = new Proxy(args[0],{
        apply(body,receiver,pair) {
          const r = roster[at++];
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],r.ctor,path);
          assert.equal(pair[1].name,r.name,path);
          current = {index:0,made:false};
          const proxy = new Proxy(pair[0],{
            construct(target,items,newTarget) {
              assert.equal(newTarget,proxy,path);
              return construct(target,items);
            }
          });
          const helper = new Proxy(pair[1],{
            apply(make,self,items) {
              assert.ok(!ctor && !current.made,path);
              assert.equal(items.length,1,path);
              assert.ok(Array.isArray(items[0]),path);
              assert.deepEqual(Array.from(items[0]),input,path);
              current.made = true;
              current.input = Reflect.apply(make,self,items);
              return current.input;
            }
          });
          const result = Reflect.apply(body,receiver,[proxy,helper]);
          assert.equal(current.index,expected.length,path);
          assert.equal(current.made,!ctor,path);
          assert.equal(result,undefined,path);
          current = undefined;
          return result;
        }
      });
      return Reflect.apply(fn,self,args);
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.deepEqual([calls,powers,at,raised,errors.size,buffers.size],
      [1,ctor ? 1 : 0,roster.length,roster.length*expected.length,
        roster.length*expected.length,ctor ? 0 : roster.length],path);
    assert.ok(!current && !throwing && !captured,path);
  };
}

function fresh(row,harness) {
  const ctx = scriptContext();
  for (const name of row.harness)
    new Script(harness.get(name),{filename:name}).runInContext(ctx,{timeout:1000});
  return ctx;
}

export function observeTypedPowerLimit({row,source,profile},harness) {
  validateTypedPowerLimit(row,profile);
  assert.equal(sha256(source),row.sha256,row.path);
  for (const [name,digest] of helpers) assert.equal(sha256(harness.get(name)),digest,name);
  const {kind} = cases.get(row.path);
  for (const mode of row.modes) {
    const raw = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(raw,{filename:row.path});
    // Run 52541839397 hit the one-second VM deadline during the pristine
    // observation. Constructor probes try a length of 2^53 across the
    // whole roster. Give those the same bound as bufferLimit. A timeout
    // still aborts the review and cannot count as an expected RangeError.
    const timeout = kind === "big" || kind === "numeric" ? 5000 : 1000;
    function run(ctx, phase) {
      try {
        return script.runInContext(ctx,{timeout});
      } catch (cause) {
        throw new Error(`${row.path} (${mode}, ${phase})`,{cause});
      }
    }
    assert.equal(run(fresh(row,harness),"pristine"),undefined,row.path);
    const ctx = fresh(row,harness);
    const power = kind === "above" || kind === "below" ? "2 ** 53" : "Math.pow(2,53)";
    assert.equal(new Script(power).runInContext(ctx,{timeout:1000}),high,row.path);
    const check = observe(ctx,row.path,kind);
    check(run(ctx,"instrumented"));
  }
  return row.modes.length;
}
