import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { factoryRoster } from "./typed-callback.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";


const cases = new Map([
  ["test/built-ins/Atomics/add/bad-range.js",{"sha256":"d117387c351bfb9783e8a332d01dd5e58a2b087cd4797660d038210170e0d533","profile":"atomicAccessBoth","kind":"range","probes":42}],
  ["test/built-ins/Atomics/add/bigint/bad-range.js",{"sha256":"3a0ebeb410b046872974c726f67950eaef439945777d9a686ed9f4e4fae6cb32","profile":"atomicAccessBoth","kind":"range","probes":14}],
  ["test/built-ins/Atomics/add/non-views.js",{"sha256":"d959bd1faf144f8f3f25a9abda31faf583dfc178d77ba8d3b140139d1ef3d851","profile":"atomicAccessHelpers","kind":"nonView","probes":24}],
  ["test/built-ins/Atomics/add/validate-arraytype-before-index-coercion.js",{"sha256":"cea7dd9ca3a4cb4df4443b5316288764827590b6f0e65e38317a69756ae8d538","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/add/validate-arraytype-before-value-coercion.js",{"sha256":"527b91c2c2334d8c329d2641c5902538baf6b4bb8305dafdcc5ac6bb08dad8df","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/and/bad-range.js",{"sha256":"15f79d9a06d04b70d33422d88fd7327c71753aee3c6fe917b3810ffef86c260c","profile":"atomicAccessBoth","kind":"range","probes":42}],
  ["test/built-ins/Atomics/and/bigint/bad-range.js",{"sha256":"83f8caf4d18b49d7903eb18bc8c7505bf769eee6b74c8ac459049fe928ee6d83","profile":"atomicAccessBoth","kind":"range","probes":14}],
  ["test/built-ins/Atomics/and/non-views.js",{"sha256":"007eb383302ee20db2232943b1be99523a887811b96508d9bef1b312a0dcbd2c","profile":"atomicAccessHelpers","kind":"nonView","probes":24}],
  ["test/built-ins/Atomics/and/validate-arraytype-before-index-coercion.js",{"sha256":"eb08ed9eac777a55ce18da0e8c04891ee8cb3397a133e7e2b05dbf587c1a2316","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/and/validate-arraytype-before-value-coercion.js",{"sha256":"304bb1750f9d2c3d9f89955f8b48d9fa6523efeed1c388842636013667256fe1","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/compareExchange/bad-range.js",{"sha256":"decb5cdd15649ebceacbf30fafed0d57e6ee26e457d43c8838912737b4c0bbd3","profile":"atomicAccessBoth","kind":"range","probes":42}],
  ["test/built-ins/Atomics/compareExchange/bigint/bad-range.js",{"sha256":"0ae03355253c0bb0bb06f78c84e5ba51fabc15c4bedd4f98307b74b581b1080f","profile":"atomicAccessBoth","kind":"range","probes":14}],
  ["test/built-ins/Atomics/compareExchange/non-views.js",{"sha256":"3900d1aae79951e86f3f1699d50d48f02fca3073b76bb5f89f9c188312bb98ce","profile":"atomicAccessHelpers","kind":"nonView","probes":24}],
  ["test/built-ins/Atomics/compareExchange/validate-arraytype-before-expectedValue-coercion.js",{"sha256":"dc987952973aed6ca3ece1ddb2a16728429bdd82e2efcb7ef61ab55de5299d8f","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/compareExchange/validate-arraytype-before-index-coercion.js",{"sha256":"23d03cb75f5c11791acf692e90ebd01651a51e7bc7a4651ac528f9fabada9ad5","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/compareExchange/validate-arraytype-before-replacementValue-coercion.js",{"sha256":"d05acf24e1026130d7b72e1cc51f6238605eb48de0957b5d22d42139398bdd6e","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/exchange/bad-range.js",{"sha256":"bda1c0fdbf218a739a4bb16793e8dafe42901f58ee18f3b58126f413a06fb8ca","profile":"atomicAccessBoth","kind":"range","probes":42}],
  ["test/built-ins/Atomics/exchange/bigint/bad-range.js",{"sha256":"ad6287838003a99c8cda665da35f97bd22b850c68b9cbfb51bd7e83dc187d58f","profile":"atomicAccessBoth","kind":"range","probes":14}],
  ["test/built-ins/Atomics/exchange/non-views.js",{"sha256":"c48abafe383ffe4b3217efa0074a190b336bfb9ff20214b7979274fa7a67eccf","profile":"atomicAccessHelpers","kind":"nonView","probes":24}],
  ["test/built-ins/Atomics/exchange/validate-arraytype-before-index-coercion.js",{"sha256":"9f8eaa397cedc22bee462c947fbb81f47fe5010cfbc653491e185f718cf772a0","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/exchange/validate-arraytype-before-value-coercion.js",{"sha256":"75fcd098fc0b5b9247aa2c39f0e1bbed8241e1b5b92468dc182d16ec992d5db4","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/load/bad-range.js",{"sha256":"3d0358f91ac715386f6164148abaf300f2a35f4307f9c675340c97d888041520","profile":"atomicAccessBoth","kind":"range","probes":294}],
  ["test/built-ins/Atomics/load/bigint/bad-range.js",{"sha256":"d77bc2e278cca7f5f283a0cc622da589a5ee99cad7e5cb94e78b5a16d58b96e7","profile":"atomicAccessBoth","kind":"range","probes":14}],
  ["test/built-ins/Atomics/load/non-views.js",{"sha256":"080ce2f69143c7ddc6bce6f863b9dc43f7b62ebe0ac060a88c799ca8975aecd0","profile":"atomicAccessHelpers","kind":"nonView","probes":24}],
  ["test/built-ins/Atomics/load/validate-arraytype-before-index-coercion.js",{"sha256":"098fc11c26fe42929aadf92c4e1965028ef84a51dd45c7c52b08325da0972d9b","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/notify/bad-range.js",{"sha256":"c54185429ab8e85d9f5b01d84b7cc4d8ca37f215bbfb0c8b31a8133298889068","profile":"atomicAccessHelpers","kind":"range","probes":7}],
  ["test/built-ins/Atomics/notify/bigint/bad-range.js",{"sha256":"11b4dd2a9f9650f439c69fb9c687a7ed67cf6b62cb5c2bfbc1bedd1abc21c654","profile":"atomicAccessHelpers","kind":"range","probes":7}],
  ["test/built-ins/Atomics/notify/non-views.js",{"sha256":"8fa7a08159ddbf46d16756fa590d0b4edff0377fcd97218df07a4010c0c954b3","profile":"atomicAccessHelpers","kind":"nonView","probes":24}],
  ["test/built-ins/Atomics/notify/validate-arraytype-before-count-coercion.js",{"sha256":"5136df781f448cd3b13cbd39bc00872ce2867f5aa02dadd186b1855f64193d77","profile":"atomicAccessTyped","kind":"poison","probes":9}],
  ["test/built-ins/Atomics/notify/validate-arraytype-before-index-coercion.js",{"sha256":"39826c4b4744c7cdc1628d2a18c04953e01bed29b36fd95dbd858c90478a525f","profile":"atomicAccessTyped","kind":"poison","probes":9}],
  ["test/built-ins/Atomics/or/bad-range.js",{"sha256":"c33ea52f10f09b57c4d5d92104dfaa79842dc15a75113039dc16343214dd8150","profile":"atomicAccessBoth","kind":"range","probes":42}],
  ["test/built-ins/Atomics/or/bigint/bad-range.js",{"sha256":"80b0ae02773ec88c88667311a72e0812a6e52ad9279d7b1abedef03c97cc444a","profile":"atomicAccessBoth","kind":"range","probes":14}],
  ["test/built-ins/Atomics/or/non-views.js",{"sha256":"c800dfffe26e7094eb024cae508aa09c88b28b93355a0d5feb7dc55dc0043cda","profile":"atomicAccessHelpers","kind":"nonView","probes":24}],
  ["test/built-ins/Atomics/or/validate-arraytype-before-index-coercion.js",{"sha256":"9554f8ceb6120153369f179fad04de21920f78c6e5796a81bc3da31c151d5e32","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/or/validate-arraytype-before-value-coercion.js",{"sha256":"2fcc415f5aa8ce52cf6a16922cd3e47b6464c930e9c551d442c84fc9648c47c9","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/store/bad-range.js",{"sha256":"cc69a2a8224dc501b46684429f3f9964d8d0304e583232d9cd90342533b947c8","profile":"atomicAccessBoth","kind":"range","probes":42}],
  ["test/built-ins/Atomics/store/bigint/bad-range.js",{"sha256":"42473584f4f2e460f9755264c318a592582856504cdb18d7e49b81cb5c760c52","profile":"atomicAccessBoth","kind":"range","probes":14}],
  ["test/built-ins/Atomics/store/non-views.js",{"sha256":"6a3a3f0c25c815fb86fa0a33fc67ec3889beeb4e81506df196f5e1753015d7fc","profile":"atomicAccessHelpers","kind":"nonView","probes":24}],
  ["test/built-ins/Atomics/store/validate-arraytype-before-index-coercion.js",{"sha256":"5397e2b0cd26148056a91877742935b0f694eb6cc9d7b602d916de14ed9c1f3c","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/store/validate-arraytype-before-value-coercion.js",{"sha256":"33c988b8c6cc7f7b1a8b78107a0adf728d1dc4c7b619842014c7532872f349ec","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/sub/bad-range.js",{"sha256":"d65537ec1ba4ba495cc0cca78beb12463a1bbdaf97d7c468ff42db24dbc0aad0","profile":"atomicAccessBoth","kind":"range","probes":42}],
  ["test/built-ins/Atomics/sub/bigint/bad-range.js",{"sha256":"f4cbb4556327cc82a9938332ee5dc9631dc7cad9dd840568728fbc76a11f9058","profile":"atomicAccessBoth","kind":"range","probes":14}],
  ["test/built-ins/Atomics/sub/non-views.js",{"sha256":"d609c0b3635f1e22de4585eff4afb2cc899b346b7dda5fcd99d1a0456fa418fa","profile":"atomicAccessHelpers","kind":"nonView","probes":24}],
  ["test/built-ins/Atomics/sub/validate-arraytype-before-index-coercion.js",{"sha256":"366eb0de725a70c88a8a4924b2191e5266abc8e14ff12e46c3727255ac369b80","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/sub/validate-arraytype-before-value-coercion.js",{"sha256":"b0b9467c06d9f430ca02a90b93dd1f64aeeecb15a84913ef0fa233d59211f623","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/wait/bad-range.js",{"sha256":"b7b1a2c9cab1d467f906932bc510fb89dca1998e835016f40b4563aedd60a1e7","profile":"atomicAccessHelpers","kind":"range","probes":7}],
  ["test/built-ins/Atomics/wait/bigint/bad-range.js",{"sha256":"a9b598179ca988b061d553d2a5bfc0e868ff841bfb427da97bdfedd07b02aa66","profile":"atomicAccessHelpers","kind":"range","probes":7}],
  ["test/built-ins/Atomics/wait/validate-arraytype-before-index-coercion.js",{"sha256":"c978858582238d8ade4b69c906bf19a9ede788dca6004c0927fbeaf9dec5e933","profile":"atomicAccessTyped","kind":"poison","probes":9}],
  ["test/built-ins/Atomics/wait/validate-arraytype-before-timeout-coercion.js",{"sha256":"c697f3a5d7640db33d3c5efb950bd532db7e4cea40e0e42517704ac4a132643a","profile":"atomicAccessTyped","kind":"poison","probes":9}],
  ["test/built-ins/Atomics/wait/validate-arraytype-before-value-coercion.js",{"sha256":"36fe9a7ce3f16b5b51554674a23061dd5b375bed65a7f464b81b20ecbebf2b75","profile":"atomicAccessTyped","kind":"poison","probes":9}],
  ["test/built-ins/Atomics/waitAsync/bad-range.js",{"sha256":"fe81eeeb4325becda392ca503ba9fc686653424bdb13ad0d765c70d09bd73fe2","profile":"atomicAccessHelpers","kind":"range","probes":8}],
  ["test/built-ins/Atomics/waitAsync/bigint/bad-range.js",{"sha256":"b3d274e96b4fa7021a7d38c9a2dc44a9a0a1e8f36c5de5065c61431723f09491","profile":"atomicAccessHelpers","kind":"range","probes":8}],
  ["test/built-ins/Atomics/waitAsync/validate-arraytype-before-index-coercion.js",{"sha256":"00dae009a5e0e27e2d0cce0d8666b08e8d97d4f0d44444710c9a203bd29da323","profile":"atomicAccessTyped","kind":"poison","probes":10}],
  ["test/built-ins/Atomics/waitAsync/validate-arraytype-before-timeout-coercion.js",{"sha256":"592372e1166d1f7489f9ee5f90d35b8cffeeeea2c3cf4f6e8cb7e65cefaf30b4","profile":"atomicAccess","kind":"poison","probes":9}],
  ["test/built-ins/Atomics/waitAsync/validate-arraytype-before-value-coercion.js",{"sha256":"bf9d74106e9d6045ccdbd3165083b9bdd17ed6bbcbecdd48949939e8648a711a","profile":"atomicAccessTyped","kind":"poison","probes":10}],
  ["test/built-ins/Atomics/xor/bad-range.js",{"sha256":"ba46468289cbaeff29197e2d890ad3e57650d2a31984913a429b1838237186fc","profile":"atomicAccessBoth","kind":"range","probes":42}],
  ["test/built-ins/Atomics/xor/bigint/bad-range.js",{"sha256":"e958f062b79a0fe9b8bb7e55e3f6f26e44153e58763e8345bfc3b7192044ca9d","profile":"atomicAccessBoth","kind":"range","probes":14}],
  ["test/built-ins/Atomics/xor/non-views.js",{"sha256":"0c1ba7f1877c417cbf870fb6a82ba26a46063c625884f58914300c6b5a619b04","profile":"atomicAccessHelpers","kind":"nonView","probes":24}],
  ["test/built-ins/Atomics/xor/validate-arraytype-before-index-coercion.js",{"sha256":"38a3b2f9aea7c6e26329a3046b504ad498d1a5b456e0ffbc5874674990a548d3","profile":"atomicAccessTyped","kind":"poison","probes":4}],
  ["test/built-ins/Atomics/xor/validate-arraytype-before-value-coercion.js",{"sha256":"3c50336904800ff4725419e0c11547d48671999c8f82582b6fa0cadbad6760b9","profile":"atomicAccessTyped","kind":"poison","probes":4}],
]);


const typed = ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"];
const helpers = ["testAtomics.js","b8a4586e68cd3af01d1297c1ed19f82c59438c731bf847b3325f81ca4b801f33"];
const guards = new Map();
for (const [profile,extra] of [
  ["atomicAccess",[]],
  ["atomicAccessTyped",[typed]],
  ["atomicAccessHelpers",[helpers]],
  ["atomicAccessBoth",[helpers,typed]]
]) {
  const meta = { flags:[], modes:["sloppy","strict"], includes:extra.map(([name]) => name) };
  guards.set(profile,pinned(select(cases,profile),new Map([[profile,meta]]),new Map([...scripts,...extra])));
}

export function permitsEval() { return false; }
export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

const integer = ["Int32Array","Int16Array","Int8Array","Uint32Array","Uint16Array","Uint8Array"];
const nonInteger = ["Float64Array","Float32Array","Float16Array","Uint8ClampedArray"];
const nonWaitable = [...nonInteger.slice(0,-1),...integer.slice(1),"Uint8ClampedArray"];
const explicit = ["Int8Array","Uint8Array","Int16Array","Uint16Array","Uint32Array",
  "Uint8ClampedArray","Float32Array","Float64Array"];

function layout(ctx,path,spec) {
  const op = path.split("/")[3], big = path.includes("/bigint/");
  const waiting = ["wait","waitAsync","notify"].includes(op);
  const async = op === "waitAsync";
  assert.equal(typeof ctx.SharedArrayBuffer,"function",path);
  assert.equal(typeof ctx.Atomics[op],"function",path);
  let ctors = [], bytes = 8, repeats = 1;
  if (spec.kind === "nonView") {
    for (const name of ["DataView","Symbol"]) assert.equal(typeof ctx[name],"function",path);
  } else if (spec.kind === "range") {
    if (waiting) {
      ctors = big ? ["BigInt64Array"] : ["Int32Array"];
      bytes = big ? 64 : op === "notify" ? 16 : 32;
    } else {
      ctors = big ? ["BigInt64Array","BigUint64Array"] : integer;
      bytes = big ? 16 : 8;
      const exclude = !big && op === "load";
      const roster = factoryRoster(ctx,big,!exclude);
      if (exclude) {
        assert.equal(typeof ctx.ArrayBuffer.prototype.resize,"function",path);
        assert.equal(typeof ctx.Symbol.iterator,"symbol",path);
        repeats = new Set(roster.filter(r => r.name !== "bound makePassthrough").map(r => r.name)).size;
        assert.equal(repeats,7,path);
      }
      if (!big) assert.deepEqual(Array.from(ctx.nonClampedIntArrayConstructors),integer.map(k => ctx[k]),path);
    }
  } else {
    ctors = spec.profile === "atomicAccess" ? explicit : waiting ? nonWaitable : nonInteger;
    if (spec.profile !== "atomicAccess") {
      factoryRoster(ctx,false,true);
      const observed = waiting ? Array.from(ctx.typedArrayConstructors).filter(c => c !== ctx.Int32Array)
        : Array.from(ctx.nonAtomicsFriendlyTypedArrayConstructors);
      assert.deepEqual(observed,ctors.map(k => ctx[k]),path);
    }
  }
  for (const ctor of ctors) assert.equal(typeof ctx[ctor],"function",path);
  const count = spec.kind === "nonView" ? 24 : ctors.length * repeats * (spec.kind === "range" ? 7 : 1);
  assert.equal(count + Number(async),spec.probes,path);
  return { op, big, waiting, async, ctors, bytes, count };
}

function pressure(path,op,big,kind) {
  const n = op === "load" ? 2 : ["wait","waitAsync","compareExchange"].includes(op) ? 4 : 3;
  const tail = Array(n-2).fill(0);
  const label = path.match(/before-([a-zA-Z]+)-coercion/)?.[1];
  const poison = label ? label === "index" ? 1 : ["timeout","replacementValue"].includes(label) ? 3 : 2 : -1;
  if (kind === "range") {
    if (op === "wait" || op === "waitAsync") tail[0] = big ? 0n : 0;
    else if (op === "compareExchange") [tail[0],tail[1]] = [10,big ? 0n : 0];
    else if (op === "xor") tail[0] = big ? 10 : 0;
    else if (op !== "load" && op !== "notify") tail[0] = big ? 10n : 10;
  }
  return { n, tail, poison, label };
}

function nonViewAt(ctx,path,i,x) {
  const byClass = new Map([[4,ctx.Boolean],[7,ctx.Number],[9,ctx.Date],[10,ctx.RegExp],
    [11,ctx.Object],[12,ctx.ArrayBuffer],[13,ctx.Error],[14,ctx.Array],[15,ctx.Function],
    [21,ctx.DataView],[22,ctx.SharedArrayBuffer]]);
  const cls = byClass.get(i);
  if (cls) assert.equal(Object.getPrototypeOf(x),cls.prototype,path);
  else if (i === 23) assert.equal(typeof x,"symbol",path);
  else {
    const values = [null,undefined,true,false,null,10,3.14,null,"Hi there",
      null,null,null,null,null,null,null,ctx.Object,ctx.Int32Array,ctx.Date,ctx.Math,ctx.Atomics];
    assert.equal(x,values[i],path);
  }
}

function extra(ctx,row,spec) {
  const {path} = row;
  const {op,big,bytes,count,ctors} = layout(ctx,path,spec);
  const {n,tail,poison} = pressure(path,op,big,spec.kind);
  const range = spec.kind === "range";
  const thrown = range ? ctx.RangeError : ctx.TypeError;
  let seen = 0, failures = 0, previous, shared, hooks = [];
  const zero = view => {
    const block = new ctx.Uint8Array(view.buffer);
    assert.equal(block.length,bytes,path);
    for (let i=0;i<bytes;i++) assert.equal(block[i],0,path);
  };
  const wrapped = new Set();
  function watch(x,key) {
    assert.equal(typeof x[key],"function",path);
    if (wrapped.has(x)) return;
    wrapped.add(x);
    x[key] = new Proxy(x[key],{
      apply(fn,self,args) {
        assert.equal(self,x,path);
        assert.equal(args.length,0,path);
        const result = Reflect.apply(fn,self,args);
        hooks.push([key,result]);
        return result;
      }
    });
  }
  const clean = noFailure(ctx,path);
  ctx.Atomics[op] = new Proxy(ctx.Atomics[op],{
    apply(fn,self,args) {
      const i = seen++, edge = i%7;
      assert.equal(self,ctx.Atomics,path);
      assert.ok(i<count,path);
      assert.equal(args.length,n,path);
      const [view,index] = args;
      if (spec.kind === "nonView") nonViewAt(ctx,path,i,view);
      else {
        const k = range ? Math.floor(i/7)%ctors.length : i;
        const ctor = ctx[ctors[k]];
        assert.equal(Object.getPrototypeOf(view),ctor.prototype,path);
        assert.equal(Object.getPrototypeOf(view.buffer),ctx.SharedArrayBuffer.prototype,path);
        assert.equal(view.byteOffset,0,path);
        assert.equal(view.length,bytes/ctor.BYTES_PER_ELEMENT,path);
        if (range) {
          if (i===0) shared = view.buffer;
          assert.equal(view.buffer,shared,path);
          if (edge===0) assert.notEqual(previous,view,path);
          else assert.equal(previous,view,path);
        } else if (previous) assert.notEqual(view.buffer,previous.buffer,path);
        previous = view;
        zero(view);
      }
      if (poison>0) watch(args[poison],"valueOf");
      for (let j=2;j<n;j++) if (j!==poison) assert.equal(args[j],tail[j-2],path);
      if (range) {
        if (edge<5) assert.equal(index,[-1,view.length,view.length*2,Infinity,-Infinity][edge],path);
        else if (edge===5) watch(index,"valueOf");
        else {
          assert.equal(index.valueOf,false,path);
          watch(index,"toString");
        }
      } else if (poison!==1) assert.equal(index,0,path);
      hooks = [];
      try { Reflect.apply(fn,self,args); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),thrown.prototype,path);
        if (range && edge>=5) {
          const expected = edge===5 ? ["valueOf",view.length] : ["toString",String(view.length)];
          assert.deepEqual(hooks,[expected],path);
        } else assert.equal(hooks.length,0,path);
        if (spec.kind!=="nonView") zero(view);
        failures++;
        throw e;
      }
      assert.fail("Atomics operation unexpectedly returned in "+path);
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(seen,count,path);
    assert.equal(failures,count,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  const guard = guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const {op,big,async,count} = layout(ctx,path,spec);
  const {label} = pressure(path,op,big,spec.kind);
  const clean = noFailure(ctx,path);
  const probes = literalProbes(ctx,path);
  const range = spec.kind === "range";
  const thrown = range ? ctx.RangeError : ctx.TypeError;
  return result => {
    clean();
    assert.equal(result,undefined,path);
    if (async) probes.same("function",'The value of `typeof Atomics.waitAsync` is "function"');
    const view = big ? "i64a" : "i32a";
    const args = range ? view+", IdxGen("+view+"), "+(big ? "0n" : "0")+", 0" :
      "typedArray, "+["index","value","timeout"].map(k => k===label ? k : "0").join(", ");
    const note = "`Atomics.waitAsync("+args+")` throws a "+thrown.name+" exception";
    for (let i=0;i<count;i++) {
      if (async) probes.throws(thrown,note);
      else probes.throws(thrown);
    }
    probes.finish(spec.probes);
    guard.trace(row,mode,spec,source,fresh => extra(fresh,row,spec));
  };
}

export const atomicAccess = makeObserver(select(cases,"atomicAccess"),monitor);
export const atomicAccessTyped = makeObserver(select(cases,"atomicAccessTyped"),monitor);
export const atomicAccessHelpers = makeObserver(select(cases,"atomicAccessHelpers"),monitor);
export const atomicAccessBoth = makeObserver(select(cases,"atomicAccessBoth"),monitor);
