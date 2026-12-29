import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { factoryRoster } from "./typed-callback.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";


const cases = new Map([
  ["test/built-ins/Atomics/add/bigint/non-shared-bufferdata.js",{"sha256":"96a5239ff971599c5e4b6f7a8acb6f9fa3ad38bee6d7a909ab2fe5ad47a6e51f","profile":"atomicCellTyped","kind":"add","probes":32}],
  ["test/built-ins/Atomics/add/expected-return-value.js",{"sha256":"fb21337d33b3a613ed4f3d04ab43c36fb0098e53fe04d4027ffbb839dc9fa676","profile":"atomicCell","kind":"add","probes":2}],
  ["test/built-ins/Atomics/add/non-shared-bufferdata.js",{"sha256":"f2dc4ccde8459f2edb52e0b2ca1427219ec520e434ba021fb94f6fac069bd479","profile":"atomicCellTyped","kind":"add","probes":96}],
  ["test/built-ins/Atomics/and/bigint/non-shared-bufferdata.js",{"sha256":"5bd8319a3f37b34f284835bb76efa9bc55f8e34fba87c8916591bc1fb682019f","profile":"atomicCellTyped","kind":"and","probes":32}],
  ["test/built-ins/Atomics/and/expected-return-value.js",{"sha256":"4b30d7ee9f5c89efc1b638b7e781bffb405c6a523a3ec599ffe43df1e604069f","profile":"atomicCell","kind":"and","probes":2}],
  ["test/built-ins/Atomics/and/non-shared-bufferdata.js",{"sha256":"7674144499381dec29baf4666603d095d4dfbde8f9d071effe77b5a15b367095","profile":"atomicCellTyped","kind":"and","probes":96}],
  ["test/built-ins/Atomics/compareExchange/bigint/non-shared-bufferdata.js",{"sha256":"a7b41f7381400e59dd5056b934388f93b83db8ff25dd21f6d1cab9d3d1020de9","profile":"atomicCellTyped","kind":"compareExchange","probes":32}],
  ["test/built-ins/Atomics/compareExchange/expected-return-value.js",{"sha256":"e76480c6a08af7654ee4c5106113742ead538a8200b5a3d64af868a0c9d75861","profile":"atomicCell","kind":"compareExchange","probes":2}],
  ["test/built-ins/Atomics/compareExchange/non-shared-bufferdata.js",{"sha256":"08b588022ec6c4d8019102515f88ec1b9c8e04c9180784223fe03462f04d7ddf","profile":"atomicCellTyped","kind":"compareExchange","probes":96}],
  ["test/built-ins/Atomics/exchange/bigint/non-shared-bufferdata.js",{"sha256":"d685c78cfac0cad13bcc00a72f4880b2a043bf9f4bffd534334c266cd24d8364","profile":"atomicCellTyped","kind":"exchange","probes":32}],
  ["test/built-ins/Atomics/exchange/expected-return-value.js",{"sha256":"b4c0f6f0163b313a6d550275b9fb4ed591c13b6c4d7664d4afdcde24740535bd","profile":"atomicCell","kind":"exchange","probes":2}],
  ["test/built-ins/Atomics/exchange/non-shared-bufferdata.js",{"sha256":"9fc2aa1e0d5bd88d7bd8394afa9e51438d60f046a6ba7ea191d313fd98baa929","profile":"atomicCellTyped","kind":"exchange","probes":96}],
  ["test/built-ins/Atomics/load/bigint/non-shared-bufferdata.js",{"sha256":"04393ade1cd03560f228dab6757a52a29ee2271c3f9ad058df77b212f5cd6a9d","profile":"atomicCellTyped","kind":"load","probes":16}],
  ["test/built-ins/Atomics/load/expected-return-value.js",{"sha256":"37d4d754c84dd44a55edc94b31f8641835e31ab97f07ecb6ded8ec6e31bb3ccd","profile":"atomicCell","kind":"load","probes":2}],
  ["test/built-ins/Atomics/load/non-shared-bufferdata.js",{"sha256":"f801853b9f23fe36d9e45a7b7b86317657a082c8472084f41b284599fa315459","profile":"atomicCellTyped","kind":"load","probes":48}],
  ["test/built-ins/Atomics/or/bigint/non-shared-bufferdata.js",{"sha256":"a4b4ef2220b5b4307e66ac7e1e913a1c0e0e712f7a77c88a810dd4763f6921b7","profile":"atomicCellTyped","kind":"or","probes":32}],
  ["test/built-ins/Atomics/or/expected-return-value.js",{"sha256":"caf34a15b754131ffe530912a07acac6b03bdd4ffbd51541b186d53fd47a7b96","profile":"atomicCell","kind":"or","probes":2}],
  ["test/built-ins/Atomics/or/non-shared-bufferdata.js",{"sha256":"7136f93ba3670ee6511881aa746fd41f9f38c568f92a208004126a98c51283d0","profile":"atomicCellTyped","kind":"or","probes":96}],
  ["test/built-ins/Atomics/store/bigint/non-shared-bufferdata.js",{"sha256":"487d23915aaeebc4951e0542f0a6895411dfd755e22a866ca9e4acf5bc83bda9","profile":"atomicCellTyped","kind":"store","probes":32}],
  ["test/built-ins/Atomics/store/expected-return-value-negative-zero.js",{"sha256":"3c3e8fb367109301ab5490c22591805f5ebc3901f14f8bf9c3e459a592ce4b32","profile":"atomicCell","kind":"store","probes":2}],
  ["test/built-ins/Atomics/store/expected-return-value.js",{"sha256":"af9b54f3765cd978fe33cf7af7974f98a786c6f7bb57c40cbdeecf673644b4f3","profile":"atomicCell","kind":"store","probes":2}],
  ["test/built-ins/Atomics/store/non-shared-bufferdata.js",{"sha256":"c13ead34f41225639d9dd3588d32f5488005bb17474e036c368eab88743bb9f9","profile":"atomicCellTyped","kind":"store","probes":96}],
  ["test/built-ins/Atomics/sub/bigint/non-shared-bufferdata.js",{"sha256":"0e9f3070b26b1d98efe28d0e739352a8cf463c1bdd99a35dde9e225853e4bfcf","profile":"atomicCellTyped","kind":"sub","probes":48}],
  ["test/built-ins/Atomics/sub/expected-return-value.js",{"sha256":"012afad82d50f1debadd2ec73ce839ccc9da8648635ed1de83617b719ec10ba0","profile":"atomicCell","kind":"sub","probes":2}],
  ["test/built-ins/Atomics/sub/non-shared-bufferdata.js",{"sha256":"5e015c14286b177913621f362ca9bdb9bdc7be3c2480fc78be118d6993ec2e7b","profile":"atomicCellTyped","kind":"sub","probes":144}],
  ["test/built-ins/Atomics/xor/bigint/non-shared-bufferdata.js",{"sha256":"bf0d1ac08042e43836dee4df21dde02194450259cb87e713764a1492c092ef0c","profile":"atomicCellTyped","kind":"xor","probes":32}],
  ["test/built-ins/Atomics/xor/expected-return-value.js",{"sha256":"f633c20e647a93a462119a89371b3700832afca3d00ec1697dea74b79f9147f6","profile":"atomicCell","kind":"xor","probes":2}],
  ["test/built-ins/Atomics/xor/non-shared-bufferdata.js",{"sha256":"05ef5b2398bbe259a33e5945791803e80646a3b8c23e2a8a34d68cca9615c92b","profile":"atomicCellTyped","kind":"xor","probes":96}],
]);


const helpers = [["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"]];
const guards = new Map();
for (const [profile,extra] of [["atomicCell",[]],["atomicCellTyped",helpers]]) {
  const meta = { flags:[], modes:["sloppy","strict"], includes:extra.map(([name]) => name) };
  guards.set(profile,pinned(select(cases,profile),new Map([[profile,meta]]),new Map([...scripts,...extra])));
}
export function permitsEval() { return false; }
export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

function action(op,input,before,result,after) {
  return {op,input,before,result,after};
}

function privateSteps(op,big) {
  const zero = big ? 0n : 0, one = big ? 1n : 1;
  const load = value => action("load",[],value,value,value);
  if (op==="load") return [load(zero)];
  const store = action("store",[one],zero,one,one);
  if (op==="store") return [store,load(one)];
  if (op==="sub") return [store,action(op,[one],one,one,zero),load(zero)];
  const input = op==="compareExchange" ? [zero,one] : [one];
  const next = op==="and" ? zero : one;
  return [action(op,input,zero,zero,next),load(next)];
}

function sharedSteps(path,op) {
  const a = 0x01008081, b = 0x01ff80ff, xor = 0x00ff007e;
  switch (op) {
    case "load": return [action(op,[],0,0,0),action(op,[],a,a,a)];
    case "store": return [path.endsWith("negative-zero.js") ?
      action(op,[-0],0,+0,+0) : action(op,[a],0,a,a)];
    case "compareExchange": return [action(op,[a,0],a,a,0)];
    case "and": return [action(op,[b],a,a,a)];
    case "or": return [action(op,[b],a,a,b)];
    case "xor": return [action(op,[b],a,a,xor)];
    case "add": case "exchange": return [action(op,[a],0,0,a)];
    case "sub": return [action(op,[a],a,a,0)];
    default: assert.fail(path);
  }
}

function layout(ctx,path,spec) {
  const shared = spec.profile==="atomicCell";
  const big = path.includes("/bigint/");
  const op = spec.kind;
  assert.equal(path.split("/")[3],op,path);
  const steps = shared ? sharedSteps(path,op) : privateSteps(op,big);
  let roster;
  if (shared) {
    assert.equal(typeof ctx.SharedArrayBuffer,"function",path);
    roster = [{ctor:ctx.Int32Array}];
  } else {
    const numeric = [ctx.Int32Array,ctx.Int16Array,ctx.Int8Array,ctx.Uint32Array,ctx.Uint16Array,ctx.Uint8Array];
    assert.equal(typeof ctx.ArrayBuffer.prototype.resize,"function",path);
    assert.equal(typeof ctx.Symbol.iterator,"symbol",path);
    roster = factoryRoster(ctx,big).filter(r => big || numeric.includes(r.ctor));
    assert.equal(roster.length,big ? 16 : 48,path);
  }
  const observations = steps.map(s => s.result);
  if (shared && op!=="load") observations.push(steps.at(-1).after);
  const negZero = path.endsWith("negative-zero.js");
  if (negZero) observations[0] = true;
  assert.equal(roster.length*observations.length,spec.probes,path);
  return {shared,steps,roster,observations,negZero};
}

function observeChecks(ctx,path,spec,checks) {
  const {observations,negZero} = checks;
  const clean = noFailure(ctx,path);
  let seen = 0;
  function wrap(fn,truth) {
    return new Proxy(fn,{
      apply(f,self,args) {
        assert.ok(seen < spec.probes,path);
        assert.equal(truth,negZero && seen===0,path);
        assert.equal(args.length,truth ? 2 : 3,path);
        const expected = observations[(seen++) % observations.length];
        assert.equal(args[0],expected,path);
        if (!truth) assert.equal(args[1],expected,path);
        assert.equal(typeof args.at(-1),"string",path);
        const result = Reflect.apply(f,self,args);
        assert.equal(result,undefined,path);
        return result;
      }
    });
  }
  ctx.assert.sameValue = wrap(ctx.assert.sameValue,false);
  ctx.assert = wrap(ctx.assert,true);
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(seen,spec.probes,path);
  };
}

function extra(ctx,path,spec) {
  const {shared,steps,roster} = layout(ctx,path,spec);
  let seen = 0, current;
  const U8 = ctx.Uint8Array;
  const little = new ctx.Uint16Array(new U8([1,0]).buffer)[0]===1;
  const Storage = shared ? ctx.SharedArrayBuffer : ctx.ArrayBuffer;
  const buffers = new Set();
  function memory(view,value) {
    const width = view.BYTES_PER_ELEMENT;
    assert.equal(view[0],value,path);
    const all = new U8(view.buffer);
    assert.equal(all.length,4*width,path);
    for (let i=0;i<all.length;i++) {
      const shift = 8*(little ? i : width-1-i);
      const expected = i>=width ? 0 : Number((BigInt(value)>>BigInt(shift))&255n);
      assert.equal(all[i],expected,path);
    }
  }
  const total = steps.length*roster.length;
  for (const op of new Set(steps.map(s => s.op))) {
    ctx.Atomics[op] = new Proxy(ctx.Atomics[op],{
      apply(fn,self,args) {
        assert.equal(self,ctx.Atomics,path);
        assert.ok(seen<total,path);
        const call = steps[seen%steps.length];
        const {ctor,name} = roster[Math.floor(seen/steps.length)];
        const [view,index] = args;
        assert.equal(call.op,op,path);
        assert.equal(index,0,path);
        assert.equal(args.length,2+call.input.length,path);
        for (let i=0;i<call.input.length;i++) assert.equal(args[2+i],call.input[i],path);
        if (seen%steps.length===0) {
          assert.ok(!buffers.has(view.buffer),path);
          buffers.add(view.buffer);
          current = view;
          assert.equal(Object.getPrototypeOf(view),ctor.prototype,path);
          assert.equal(Object.getPrototypeOf(view.buffer),Storage.prototype,path);
          assert.equal(view.byteOffset,0,path);
          assert.equal(view.length,4,path);
          if (shared) assert.equal(view.buffer.growable,false,path);
          else {
            const tracking = ["bound makeResizableArrayBuffer","bound makeGrownArrayBuffer",
              "bound makeShrunkArrayBuffer"].includes(name);
            assert.equal(view.buffer.resizable,tracking,path);
            const factor = tracking && name!=="bound makeGrownArrayBuffer" ? 2 : 1;
            assert.equal(view.buffer.maxByteLength,view.byteLength*factor,path);
          }
        } else assert.equal(view,current,path);
        memory(view,call.before);
        const value = Reflect.apply(fn,self,args);
        assert.equal(value,call.result,path);
        memory(view,call.after);
        seen++;
        return value;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(seen,total,path);
    assert.equal(buffers.size,roster.length,path);
    memory(current,steps.at(-1).after);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const path = row.path;
  const check = observeChecks(ctx,path,spec,layout(ctx,path,spec));
  return result => {
    check(result);
    guard.trace(row,mode,spec,source,fresh => extra(fresh,path,spec));
  };
}

export const atomicCell = makeObserver(select(cases,"atomicCell"),monitor);
export const atomicCellTyped = makeObserver(select(cases,"atomicCellTyped"),monitor);
