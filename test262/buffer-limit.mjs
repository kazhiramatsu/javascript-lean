import assert from "node:assert/strict";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/allocation-limit.js",{"sha256":"17b423355c741aadcda75c9bfcc1888f239b7abf8a7d0198c46ca9b1f65eca6c","kind":"allocation-limit","profile":"bufferLimit","shared":false,"probes":2,"max":false}],
  ["test/built-ins/ArrayBuffer/options-maxbytelength-allocation-limit.js",{"sha256":"f5481eb6ce999ffe34f8625953291755cdc0807f55cf7a0e378eaec3cd7b33e4","kind":"options-maxbytelength-allocation-limit","profile":"bufferLimit","shared":false,"probes":2,"max":true}],
  ["test/built-ins/SharedArrayBuffer/allocation-limit.js",{"sha256":"631dc455063b76484a78de3761cb708b105fc9d9f76c160534fddb62679620bb","kind":"allocation-limit","profile":"bufferLimit","shared":true,"probes":2,"max":false}],
  ["test/built-ins/SharedArrayBuffer/options-maxbytelength-allocation-limit.js",{"sha256":"c11e9092d48d4f9fe2f64aa8bea87f2b65bfa47c8bbc6fd02529d058ea3f3781","kind":"options-maxbytelength-allocation-limit","profile":"bufferLimit","shared":true,"probes":2,"max":true}],
]);

// The runtime can collect the heap several times before rejecting an
// allocation request of several PiB. Keep both runs bounded separately.
const profiles = new Map([["bufferLimit",{modes:["sloppy","strict"],flags:[],scriptTimeoutMs:5000}]]);
const { verifyEval, requireSource, trace } = pinned(cases,profiles);


const sizes = [7 * 2**50,2**53 - 1];

// Capture the actual capacity requests in a second, independent realm.
// No allocation limit or constructor result is injected by this observer.
function auxiliary(ctx,path,spec) {
  const name = spec.shared ? "SharedArrayBuffer" : "ArrayBuffer";
  const ctor = ctx[name];
  const caught = [];
  const proxy = new Proxy(ctor,{construct(fn,args,target) {
    const i = caught.length;
    assert.ok(i < sizes.length,path);
    assert.equal(target,proxy,path);
    assert.equal(args.length,spec.max ? 2 : 1,path);
    assert.ok(Number.isSafeInteger(sizes[i]),path);
    if (spec.max) {
      assert.equal(args[0],0,path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[1]),["maxByteLength"],path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(args[1],"maxByteLength"),{
        value:sizes[i], writable:true, enumerable:true, configurable:true
      },path);
    } else {
      assert.equal(args[0],sizes[i],path);
    }
    try {
      return Reflect.construct(fn,args,fn);
    } catch (e) {
      assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
      caught.push(e);
      throw e;
    }
  }});
  ctx[name] = proxy;
  return value => {
    assert.equal(value,undefined,path);
    assert.equal(caught.length,2,path);
    assert.notEqual(caught[0],caught[1],path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const probes = literalProbes(ctx,row.path);
  const prefix = spec.max ? "`maxByteLength` option is " : "`length` parameter is ";
  return value => {
    assert.equal(value,undefined,row.path);
    probes.throws(ctx.RangeError,prefix+"7 PiB");
    probes.throws(ctx.RangeError,prefix+"Math.pow(2, 53) - 1");
    probes.finish(spec.probes);
    trace(row,mode,spec,source,fresh => auxiliary(fresh,row.path,spec));
  };
}

export function validateBufferLimit(row,profile) {
  const spec = cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  const features = [...(spec.shared ? ["SharedArrayBuffer"] : []),
    ...(spec.max ? ["resizable-arraybuffer"] : [])];
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],features,[],["assert.js","sta.js"]],row.path);
}

export function observeBufferLimit({row,source,profile},harness) {
  validateBufferLimit(row,profile);
  assert.equal(verifyEval(row,profile,harness),false,row.path);
  const spec = cases.get(row.path);
  requireSource(row,spec,source);
  for (const mode of row.modes) {
    trace(row,mode,spec,source,ctx => monitor(ctx,row,mode,spec,source));
  }
  return row.modes.length;
}
