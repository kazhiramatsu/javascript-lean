import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-fixed-to-larger-no-resizable.js",{"sha256":"1a98d1fe930eca0a93c9140e3bc9ab27053428d0d51c988c86556d9cbedcd9b4","profile":"bufferMove","op":"transfer","flex":false,"summary":false,"requested":5,"probes":8}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-fixed-to-larger.js",{"sha256":"efc428fed875d0b5313fb87d77b39aa59d4e2828b944f8bf8a1c3df1bae80aef","profile":"bufferMove","op":"transfer","flex":false,"summary":true,"requested":5,"probes":10}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-fixed-to-same-no-resizable.js",{"sha256":"de60a07942f37ea8f69464c1cf429f5aa6ca0f3264f72884f256062da2d30b97","profile":"bufferMove","op":"transfer","flex":false,"summary":false,"requested":null,"probes":7}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-fixed-to-same.js",{"sha256":"1341a3ec20fa9f79aa9762293b46c9dcd67a52285a79d082732f8a1af9d60cb8","profile":"bufferMove","op":"transfer","flex":false,"summary":true,"requested":null,"probes":9}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-fixed-to-smaller-no-resizable.js",{"sha256":"f2b64c7d48fd3261768c79a89766d5ecfb199c6bc0b30b2363e631eadb85fcc0","profile":"bufferMove","op":"transfer","flex":false,"summary":false,"requested":3,"probes":6}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-fixed-to-smaller.js",{"sha256":"091035d532f3018d6146bb1f4b5e4a895612e12dee444a2a42b792acd6d3a773","profile":"bufferMove","op":"transfer","flex":false,"summary":true,"requested":3,"probes":8}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-fixed-to-zero-no-resizable.js",{"sha256":"dea8c4ed867b88f3acfb9fd448b005fe5c67225b2f9f39c5424abab49b158089","profile":"bufferMove","op":"transfer","flex":false,"summary":false,"requested":0,"probes":3}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-fixed-to-zero.js",{"sha256":"785a043f1788b4cc913b488d476d60483d14f65eed5b2c7bcffab96a86bae151","profile":"bufferMove","op":"transfer","flex":false,"summary":true,"requested":0,"probes":5}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-resizable-to-larger.js",{"sha256":"430db3247ddacc51a9d3f0469c87c66a75cb05a4b4f3d3682dee921fafb20c23","profile":"bufferMove","op":"transfer","flex":true,"summary":true,"requested":5,"probes":10}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-resizable-to-same.js",{"sha256":"f65a80fac460f941bd0028a8a0faca3d2647d4d245ad27aa4f4cf5d261893991","profile":"bufferMove","op":"transfer","flex":true,"summary":true,"requested":null,"probes":9}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-resizable-to-smaller.js",{"sha256":"58c96847b6cf028b8ec38628bfd050f78539e14faafe0f4a37e0bdcd61f62eba","profile":"bufferMove","op":"transfer","flex":true,"summary":true,"requested":3,"probes":8}],
  ["test/built-ins/ArrayBuffer/prototype/transfer/from-resizable-to-zero.js",{"sha256":"8d7b27e86749e81efc6767b00fa03f83cbf872c71e469c59b5ebfbad0f235dab","profile":"bufferMove","op":"transfer","flex":true,"summary":true,"requested":0,"probes":5}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-fixed-to-larger-no-resizable.js",{"sha256":"35e1179a5881f44e5d2fba231e5bb13d145a33ced5286739679dbe1dfad6bbf0","profile":"bufferMove","op":"transferToFixedLength","flex":false,"summary":false,"requested":5,"probes":8}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-fixed-to-larger.js",{"sha256":"01e13ec5157c4f485a659bef6e131833ab44a16be094cf042258dc507a645daa","profile":"bufferMove","op":"transferToFixedLength","flex":false,"summary":true,"requested":5,"probes":10}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-fixed-to-same-no-resizable.js",{"sha256":"29752e7ce6dfe8b80a4614f12142c793bd86b3c5d2880580ca7e41318dab52e5","profile":"bufferMove","op":"transferToFixedLength","flex":false,"summary":false,"requested":null,"probes":7}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-fixed-to-same.js",{"sha256":"a52aa7ca6216448864a64bdc9dba0a7783b7aeda941482399b3d94f0b92eb497","profile":"bufferMove","op":"transferToFixedLength","flex":false,"summary":true,"requested":null,"probes":9}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-fixed-to-smaller-no-resizable.js",{"sha256":"e7ea754e35b738b95478a31e9b7e71396fbeaeddd1ec7404399d02c196206cd1","profile":"bufferMove","op":"transferToFixedLength","flex":false,"summary":false,"requested":3,"probes":6}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-fixed-to-smaller.js",{"sha256":"4e22393136ba32abdebbed934909ce8ec9b266e19f7136be429090ca060593b3","profile":"bufferMove","op":"transferToFixedLength","flex":false,"summary":true,"requested":3,"probes":8}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-fixed-to-zero-no-resizable.js",{"sha256":"28f2a0abe26e5a167c450b1e394a5ec7c1c8dffa8a0b50ed23e4860046362b93","profile":"bufferMove","op":"transferToFixedLength","flex":false,"summary":false,"requested":0,"probes":3}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-fixed-to-zero.js",{"sha256":"aacebcfbbb998978936de0b3a5c20b4b66ab0aeac6ce287a9d0e888f66155568","profile":"bufferMove","op":"transferToFixedLength","flex":false,"summary":true,"requested":0,"probes":5}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-resizable-to-larger.js",{"sha256":"06b23c08e35d5f8de2022ac4947e0954200e7d66be162bc4f86c0e1f75c7865e","profile":"bufferMove","op":"transferToFixedLength","flex":true,"summary":true,"requested":5,"probes":10}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-resizable-to-same.js",{"sha256":"e191ce2c6c4b260d238debdd1c550b932c0b00bca7a41758d8452a411783f29c","profile":"bufferMove","op":"transferToFixedLength","flex":true,"summary":true,"requested":null,"probes":9}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-resizable-to-smaller.js",{"sha256":"589eeac268e2140fdacdcb7136d986b86b09d836fb212a7c452f35855db1b158","profile":"bufferMove","op":"transferToFixedLength","flex":true,"summary":true,"requested":3,"probes":8}],
  ["test/built-ins/ArrayBuffer/prototype/transferToFixedLength/from-resizable-to-zero.js",{"sha256":"9af517a2d64015e2be5877339bd3e4d330d24ed8aa0ed9245d9a701707c73fcd","profile":"bufferMove","op":"transferToFixedLength","flex":true,"summary":true,"requested":0,"probes":5}],
]);

const profiles = new Map([["bufferMove",{modes:["sloppy","strict"],flags:[]}]]);
export const { verifyEval, permitsEval, requireSource, trace } = pinned(cases,profiles);

function inspect(ctx,path,spec) {
  const {ArrayBuffer,Uint8Array,TypeError} = ctx;
  const proto = ArrayBuffer.prototype;
  const flex = spec.op === "transfer" && spec.flex;
  const length = spec.requested ?? 4;
  const maximum = flex ? 8 : length;
  const initial = [1,2,3,4];
  const bytes = Array.from({length},(_,i) => initial[i] ?? 0);
  function view(array,owner,expected) {
    assert.equal(Object.getPrototypeOf(array),Uint8Array.prototype,path);
    assert.equal(array.buffer,owner,path);
    assert.equal(array.length,expected.length,path);
    assert.equal(array.byteLength,expected.length,path);
    assert.equal(array.byteOffset,0,path);
    for (const [i,b] of expected.entries()) assert.equal(array[i],b,path);
    assert.equal(array[expected.length],undefined,path);
  }
  function before() {
    const a = ctx.source;
    assert.equal(Object.getPrototypeOf(a),proto,path);
    assert.equal(a.detached,false,path);
    assert.equal(a.byteLength,4,path);
    assert.equal(a.maxByteLength,spec.flex ? 8 : 4,path);
    assert.equal(a.resizable,spec.flex,path);
    view(ctx.sourceArray,a,initial);
  }
  function after(dest,final) {
    const a = ctx.source;
    assert.notEqual(a,dest,path);
    assert.equal(Object.getPrototypeOf(a),proto,path);
    assert.equal(a.detached,true,path);
    assert.equal(a.byteLength,0,path);
    assert.equal(a.maxByteLength,0,path);
    assert.equal(a.resizable,spec.flex,path);
    view(ctx.sourceArray,a,[]);
    assert.equal(Object.getPrototypeOf(dest),proto,path);
    assert.equal(dest.detached,false,path);
    assert.equal(dest.byteLength,length,path);
    assert.equal(dest.maxByteLength,maximum,path);
    assert.equal(dest.resizable,flex,path);
    view(new Uint8Array(dest),dest,bytes);
    if (final) {
      assert.equal(Object.hasOwn(ctx,"destArray"),length !== 0,path);
      if (length !== 0) view(ctx.destArray,dest,bytes);
    }
  }
  return {proto,TypeError,before,after,flex,length,maximum,bytes};
}

// Keep the native methods in the main execution. An independent execution
// records the caller's byte view at operation entry, the two slots at return
// and the detached slice failure before later assertion reads.
function traced(ctx,path,spec) {
  const e = inspect(ctx,path,spec);
  const reads = [];
  let dest, moved = 0;
  const op = spec.op;
  e.proto[op] = new Proxy(e.proto[op],{
    apply(fn,self,args) {
      assert.equal(++moved,1,path);
      assert.equal(self,ctx.source,path);
      assert.deepEqual([...args],spec.requested === null ? [] : [spec.requested],path);
      e.before();
      dest = Reflect.apply(fn,self,args);
      e.after(dest,false);
      return dest;
    }
  });
  e.proto.slice = new Proxy(e.proto.slice,{
    apply(fn,self,args) {
      const event = {self,arity:args.length,moved,dest};
      reads.push(event);
      try {
        event.value = Reflect.apply(fn,self,args);
        return event.value;
      } catch (error) {
        event.error = error;
        throw error;
      }
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(moved,1,path);
    assert.equal(ctx.dest,dest,path);
    assert.equal(reads.length,1,path);
    const event = reads[0];
    assert.equal(event.self,ctx.source,path);
    assert.equal(event.arity,0,path);
    assert.equal(event.moved,1,path);
    assert.equal(event.dest,dest,path);
    assert.equal(Object.hasOwn(event,"value"),false,path);
    assert.equal(Object.getPrototypeOf(event.error),e.TypeError.prototype,path);
    assert.equal(event.error.constructor,e.TypeError,path);
    e.after(dest,true);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  requireSource(row,spec,source);
  const e = inspect(ctx,path,spec);
  const checks = literalProbes(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    checks.same(0,"source.byteLength");
    checks.throws(e.TypeError);
    if (spec.summary) checks.same(e.flex,"dest.resizable");
    checks.same(e.length,"dest.byteLength");
    if (spec.summary) checks.same(e.maximum,"dest.maxByteLength");
    for (const [i,b] of e.bytes.entries()) checks.same(b,"destArray["+i+"]");
    checks.finish(spec.probes);
    e.after(ctx.dest,true);
    trace(row,mode,spec,source,fresh => traced(fresh,path,spec));
  };
}

export const bufferMove = makeObserver(cases,monitor);
