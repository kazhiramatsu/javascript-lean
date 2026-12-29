import assert from "node:assert/strict";
import { makeObserver, noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { detachHost } from "./realm.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Atomics/notify/bigint/non-bigint64-typedarray-throws.js",{"sha256":"65d7fee536aea3846ce5edcd32298b6332012d93258f0995fc2245595ba8322e","profile":"atomicWaitReceiver","kind":"wait","probes":2,"initial":{"name":"i64a","cls":"BigUint64Array","shared":true,"length":8},"calls":[{"receiver":"i64a","args":["0","0"]},{"receiver":"i64a","args":["poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/notify/bigint/non-shared-bufferdata-non-shared-int-views-throws.js",{"sha256":"0a33db2dd31190ce99ee5dcbc3faf516f2e1e588038f40c18e0470ba9298a07a","profile":"atomicWaitReceiver","kind":"notify","probes":1,"initial":{"name":"nonsab","shared":false,"bytes":64},"calls":[{"receiver":"new BigUint64Array(nonsab)","args":["poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/notify/bigint/null-bufferdata-throws.js",{"sha256":"a2c1496315008a4170b3fb7183d01d903fc266eedaa4ae2054cc4dbfad187a62","profile":"atomicWaitReceiverDetach","kind":"notify","probes":1,"initial":{"name":"i64a","cls":"BigInt64Array","shared":false,"length":8},"calls":[{"receiver":"i64a","args":["poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/notify/non-int32-typedarray-throws.js",{"sha256":"10625a2a35a2a5c640bd822f8bae980bbbd9331b15c640ad27caadc8e749f0c2","profile":"atomicWaitReceiver","kind":"notify","probes":9,"calls":[{"receiver":"view","args":["poisoned","poisoned"],"local":["Float64Array",8]},{"receiver":"view","args":["poisoned","poisoned"],"local":["Float32Array",4]},{"receiver":"view","args":["poisoned","poisoned"],"local":["Float16Array",2]},{"receiver":"view","args":["poisoned","poisoned"],"local":["Int16Array",2]},{"receiver":"view","args":["poisoned","poisoned"],"local":["Int8Array",1]},{"receiver":"new Uint32Array()","args":["poisoned","poisoned"],"local":["Uint32Array",4]},{"receiver":"view","args":["poisoned","poisoned"],"local":["Uint16Array",2]},{"receiver":"view","args":["poisoned","poisoned"],"local":["Uint8Array",1]},{"receiver":"view","args":["poisoned","poisoned"],"local":["Uint8ClampedArray",1]}]}],
  ["test/built-ins/Atomics/notify/non-shared-bufferdata-non-shared-int-views-throws.js",{"sha256":"b9970f90674c3b62a8f1e3bf53ff5de2cb10eecc1d4a2446c63b6871ef7fbe0d","profile":"atomicWaitReceiver","kind":"notify","probes":6,"initial":{"name":"nonsab","shared":false,"bytes":16},"calls":[{"receiver":"new Int16Array(nonsab)","args":["poisoned","poisoned"]},{"receiver":"new Int8Array(nonsab)","args":["poisoned","poisoned"]},{"receiver":"new Uint32Array(nonsab)","args":["poisoned","poisoned"]},{"receiver":"new Uint16Array(nonsab)","args":["poisoned","poisoned"]},{"receiver":"new Uint8Array(nonsab)","args":["poisoned","poisoned"]},{"receiver":"new Uint8ClampedArray(nonsab)","args":["poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/notify/non-shared-int-views.js",{"sha256":"7797b59f85197d70b352b0ab2c6f94c88fdd1ba209c119babba997745d49342d","profile":"atomicWaitReceiver","kind":"notify","probes":6,"initial":{"name":"sab","shared":true,"bytes":16},"calls":[{"receiver":"new Int16Array(sab)","args":["poisoned","poisoned"]},{"receiver":"new Int8Array(sab)","args":["poisoned","poisoned"]},{"receiver":"new Uint32Array(sab)","args":["poisoned","poisoned"]},{"receiver":"new Uint16Array(sab)","args":["poisoned","poisoned"]},{"receiver":"new Uint8Array(sab)","args":["poisoned","poisoned"]},{"receiver":"new Uint8ClampedArray(sab)","args":["poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/notify/not-a-typedarray-throws.js",{"sha256":"7f3ee77dc71cbfed2b52dd5cc94e81d3626e0b60f8943c32ec690c4ac6798a93","profile":"atomicWaitReceiver","kind":"wait","probes":2,"calls":[{"receiver":"{}","args":["0","0","0"]},{"receiver":"{}","args":["poisoned","poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/notify/not-an-object-throws.js",{"sha256":"f6584661f1c458345e1ddb9e8e67f36da2d4a862aa4c24a2c4c8d643d9437614","profile":"atomicWaitReceiver","kind":"notify","probes":7,"calls":[{"receiver":"null","args":["poisoned","poisoned"]},{"receiver":"undefined","args":["poisoned","poisoned"]},{"receiver":"true","args":["poisoned","poisoned"]},{"receiver":"false","args":["poisoned","poisoned"]},{"receiver":"\"***string***\"","args":["poisoned","poisoned"]},{"receiver":"Number.NEGATIVE_INFINITY","args":["poisoned","poisoned"]},{"receiver":"Symbol(\"***symbol***\")","args":["poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/notify/null-bufferdata-throws.js",{"sha256":"5b081cd0e8c161da43cae65322d368214c2f8aa75a1dfbd365d80dcbecea836d","profile":"atomicWaitReceiverDetach","kind":"notify","probes":1,"initial":{"name":"i32a","cls":"Int32Array","shared":false,"length":4},"calls":[{"receiver":"i32a","args":["poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/wait/bigint/non-bigint64-typedarray-throws.js",{"sha256":"602776bc94e104b1090816785b6202cdf79e42383dfd1e8b0a2d4d6ff0924d26","profile":"atomicWaitReceiver","kind":"wait","probes":2,"initial":{"name":"i64a","cls":"BigUint64Array","shared":true,"length":1},"calls":[{"receiver":"i64a","args":["0","0n","0"]},{"receiver":"i64a","args":["poisoned","poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/wait/bigint/null-bufferdata-throws.js",{"sha256":"40225bfc520cdb8a35f998efa87734e26026d2fbf867c2a81c427a8477ad7100","profile":"atomicWaitReceiverDetach","kind":"wait","probes":1,"initial":{"name":"i64a","cls":"BigInt64Array","shared":false,"length":4},"calls":[{"receiver":"i64a","args":["poisoned","poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/wait/non-int32-typedarray-throws.js",{"sha256":"f3f961dfa9e312c8ce3f28b7add10444011b30a823e42b6606f7b45e1626f1b9","profile":"atomicWaitReceiver","kind":"wait","probes":9,"calls":[{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Float64Array",8]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Float32Array",4]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Float16Array",2]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Int16Array",2]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Int8Array",1]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Uint32Array",4]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Uint16Array",2]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Uint8Array",1]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Uint8ClampedArray",1]}]}],
  ["test/built-ins/Atomics/wait/not-a-typedarray-throws.js",{"sha256":"d3cce60cab90f38d5b28b18ddf99bdeda5e315f1fe1991c6949859b751cf0d0a","profile":"atomicWaitReceiver","kind":"wait","probes":2,"calls":[{"receiver":"{}","args":["0","0","0"]},{"receiver":"{}","args":["poisoned","poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/wait/not-an-object-throws.js",{"sha256":"3920d8212d9979f7ecd2f13dd451008536875992096678dfcaaa1c884ffd94c5","profile":"atomicWaitReceiver","kind":"wait","probes":7,"calls":[{"receiver":"null","args":["poisoned","poisoned","poisoned"]},{"receiver":"undefined","args":["poisoned","poisoned","poisoned"]},{"receiver":"true","args":["poisoned","poisoned","poisoned"]},{"receiver":"false","args":["poisoned","poisoned","poisoned"]},{"receiver":"\"***string***\"","args":["poisoned","poisoned","poisoned"]},{"receiver":"Number.NEGATIVE_INFINITY","args":["poisoned","poisoned","poisoned"]},{"receiver":"Symbol(\"***symbol***\")","args":["poisoned","poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/wait/null-bufferdata-throws.js",{"sha256":"d978398396b8e383263e4b3e2c089ccf2f9066df543f27da626fd7267c8bb356","profile":"atomicWaitReceiverDetach","kind":"wait","probes":1,"initial":{"name":"i32a","cls":"Int32Array","shared":false,"length":4},"calls":[{"receiver":"i32a","args":["poisoned","poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/waitAsync/bigint/non-bigint64-typedarray-throws.js",{"sha256":"ab1e47d03650de6730e7131ba11a38bf2538a9d8a008765ce70d4869b1b78704","profile":"atomicWaitReceiver","kind":"waitAsync","probes":2,"calls":[{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["BigUint64Array",8]}]}],
  ["test/built-ins/Atomics/waitAsync/bigint/not-a-typedarray-throws.js",{"sha256":"c37befcc068a3d907bd161d2ca220cf46ddca5299f8545a425dd4e33fb8ad16c","profile":"atomicWaitReceiver","kind":"waitAsync","probes":3,"calls":[{"receiver":"{}","args":["0","0n","0"]},{"receiver":"{}","args":["poisoned","poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/waitAsync/bigint/not-an-object-throws.js",{"sha256":"0d57864c7cc45bf112f8f52ad28547edafdd8080838c8b5f903bf48749f387df","profile":"atomicWaitReceiver","kind":"waitAsync","probes":8,"calls":[{"receiver":"null","args":["poisoned","poisoned","poisoned"]},{"receiver":"undefined","args":["poisoned","poisoned","poisoned"]},{"receiver":"true","args":["poisoned","poisoned","poisoned"]},{"receiver":"false","args":["poisoned","poisoned","poisoned"]},{"receiver":"\"***string***\"","args":["poisoned","poisoned","poisoned"]},{"receiver":"Number.NEGATIVE_INFINITY","args":["poisoned","poisoned","poisoned"]},{"receiver":"Symbol(\"***symbol***\")","args":["poisoned","poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/waitAsync/bigint/null-bufferdata-throws.js",{"sha256":"03e622c02c61b57d33fe90034d80fcf892dccc70a69662064e29e28527a029b2","profile":"atomicWaitReceiverDetach","kind":"waitAsync","probes":2,"initial":{"name":"i64a","cls":"BigInt64Array","shared":false,"length":4},"calls":[{"receiver":"i64a","args":["poisoned","poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/waitAsync/non-int32-typedarray-throws.js",{"sha256":"49f8be6888cb021ce89de2bcc4f6c43fa847c837f62f99c1dc19ac29fba00d23","profile":"atomicWaitReceiver","kind":"waitAsync","probes":10,"calls":[{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Float64Array",8]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Float32Array",4]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Float16Array",2]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Int16Array",2]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Int8Array",1]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Uint32Array",4]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Uint16Array",2]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Uint8Array",1]},{"receiver":"view","args":["poisoned","poisoned","poisoned"],"local":["Uint8ClampedArray",1]}]}],
  ["test/built-ins/Atomics/waitAsync/not-a-typedarray-throws.js",{"sha256":"da37c6dfc8def8fa9f4e0affdd010152d16f1edd9458dc929670aaba36b9e616","profile":"atomicWaitReceiver","kind":"waitAsync","probes":3,"calls":[{"receiver":"{}","args":["0","0","0"]},{"receiver":"{}","args":["poisoned","poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/waitAsync/not-an-object-throws.js",{"sha256":"66328505f5ab5f9d0dde7a5367d30433dbd7b904c3976e0bad5b173011735152","profile":"atomicWaitReceiver","kind":"waitAsync","probes":8,"calls":[{"receiver":"null","args":["poisoned","poisoned","poisoned"]},{"receiver":"undefined","args":["poisoned","poisoned","poisoned"]},{"receiver":"true","args":["poisoned","poisoned","poisoned"]},{"receiver":"false","args":["poisoned","poisoned","poisoned"]},{"receiver":"\"***string***\"","args":["poisoned","poisoned","poisoned"]},{"receiver":"Number.NEGATIVE_INFINITY","args":["poisoned","poisoned","poisoned"]},{"receiver":"Symbol(\"***symbol***\")","args":["poisoned","poisoned","poisoned"]}]}],
  ["test/built-ins/Atomics/waitAsync/null-bufferdata-throws.js",{"sha256":"fa546e97c3a41bc71ebc7ff560e363e50a777d2fa263c29f22b03cfa603f2e52","profile":"atomicWaitReceiverDetach","kind":"waitAsync","probes":2,"initial":{"name":"i32a","cls":"Int32Array","shared":false,"length":4},"calls":[{"receiver":"i32a","args":["poisoned","poisoned","poisoned"]}]}],
]);

const core = "atomicWaitReceiver", detached = core+"Detach";
const guards = new Map([core,detached].map(profile => {
  const helpers = new Map(scripts), includes=[];
  if (profile === detached) {
    includes.push("detachArrayBuffer.js");
    helpers.set("detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e");
  }
  const rows = select(cases,profile);
  const profiles = new Map([[profile,{includes,modes:["sloppy","strict"],flags:[]}]]);
  return [profile,pinned(rows,profiles,helpers)];
}));

export function verifyEval(row,profile,harness) {
  return guards.get(profile)?.verifyEval(row,profile,harness) ?? false;
}

export function permitsEval(row,profile) {
  return guards.get(profile)?.permitsEval(row,profile) ?? false;
}

function labels(call) {
  let setup="";
  if (call.local) {
    const [cls,n]=call.local;
    const space=cls === "BigUint64Array" ? "" : " ";
    const count=n === 1 ? "" : " * "+n;
    setup="const view = new "+cls+"("+space+"new SharedArrayBuffer("+cls+".BYTES_PER_ELEMENT"+
      count+")"+space+"); ";
  }
  return "`"+setup+"Atomics.waitAsync("+call.receiver+", "+call.args.join(", ")+
    ")` throws a TypeError exception";
}

// Extra records belong to a second realm. The first run keeps the native
// constructors and the actual Atomics method unchanged.
function extra(ctx,path,spec) {
  const {kind,calls,initial} = spec;
  const transfer=spec.profile === detached ? detachHost(ctx) : undefined;
  const clean = noFailure(ctx,path);
  const {Uint8Array:Bytes,ArrayBuffer:AB,SharedArrayBuffer:SAB,TypeError:Type} = ctx;
  const ops=ctx.Atomics;
  const arrays = [], blocks = [], all = new Set(), empty = new Set();
  let cursor=0, arrayIndex=0, blockIndex=0, poison, detachedBuffer;
  const ctors = new Map();
  for (const cls of ["Int8Array","Int16Array","Int32Array","Uint8Array","Uint16Array",
      "Uint32Array","Uint8ClampedArray","Float16Array","Float32Array","Float64Array",
      "BigInt64Array","BigUint64Array","ArrayBuffer","SharedArrayBuffer"]) {
    const ctor=ctx[cls];
    assert.equal(typeof ctor,"function",path);
    ctors.set(cls,ctor);
    ctx[cls] = new Proxy(ctor,{
      construct(fn,args,receiver) {
        const value=Reflect.construct(fn,args,receiver);
        assert.equal(Object.getPrototypeOf(value),ctor.prototype,path);
        assert.ok(!all.has(value),path);
        all.add(value);
        const record={cls,value,args:[...args]};
        if (ctor === AB || ctor === SAB) blocks.push(record);
        else arrays.push(record);
        return value;
      }
    });
  }

  const width = cls => ctors.get(cls).BYTES_PER_ELEMENT;
  function block(shared,bytes) {
    const record=blocks[blockIndex++];
    assert.equal(record?.cls,shared ? "SharedArrayBuffer" : "ArrayBuffer",path);
    assert.deepEqual(record.args,[bytes],path);
    assert.equal(record.value.byteLength,bytes,path);
    assert.equal(shared ? record.value.growable : record.value.resizable,false,path);
    for (const byte of new Bytes(record.value)) assert.equal(byte,0,path);
    return record.value;
  }

  function array(cls,buffer) {
    const record=arrays[arrayIndex++];
    assert.equal(record?.cls,cls,path);
    const view=record.value;
    if (buffer) {
      assert.equal(record.args.length,1,path);
      assert.equal(record.args[0],buffer,path);
      assert.equal(view.buffer,buffer,path);
      assert.equal(view.length,buffer.byteLength/width(cls),path);
    } else {
      assert.equal(record.args.length,0,path);
      assert.equal(Object.getPrototypeOf(view.buffer),AB.prototype,path);
      assert.ok(!all.has(view.buffer),path);
      assert.equal(view.buffer.byteLength,0,path);
      assert.equal(view.length,0,path);
    }
    assert.equal(view.byteOffset,0,path);
    return view;
  }

  let root,top;
  function outer() {
    if (!initial || root) return;
    root=block(initial.shared,initial.bytes ?? initial.length*width(initial.cls));
    if (initial.cls) top=array(initial.cls,root);
  }

  if (transfer) {
    ctx.$DETACHBUFFER = new Proxy(ctx.$DETACHBUFFER,{
      apply(fn,self,args) {
        assert.equal(detachedBuffer,undefined,path);
        assert.equal(cursor,0,path);
        outer();
        assert.equal(args.length,1,path);
        assert.equal(args[0],root,path);
        assert.equal(root.detached,false,path);
        const result = Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
        assert.equal(root.detached,true,path);
        assert.equal(root.byteLength,0,path);
        assert.equal(top.buffer,root,path);
        assert.equal(top.length,0,path);
        detachedBuffer=root;
        return result;
      }
    });
  }

  function checkReceiver(call,v) {
    outer();
    let local;
    if (call.local) {
      const [cls,n] = call.local;
      local=array(cls,block(true,n*width(cls)));
    }
    const ctor=/^new ([A-Za-z0-9]+Array)\((sab|nonsab)?\)$/.exec(call.receiver);
    if (ctor) {
      if (ctor[2]) assert.equal(ctor[2],initial.name,path);
      const expected=array(ctor[1],ctor[2] ? root : undefined);
      assert.equal(v,expected,path);
      if (local) assert.notEqual(local,v,path);
      return;
    }
    switch (call.receiver) {
      case "view": assert.ok(local,path); return assert.equal(v,local,path);
      case "i32a": case "i64a":
        assert.equal(call.receiver,initial.name,path);
        if (transfer) assert.equal(root,detachedBuffer,path);
        return assert.equal(v,top,path);
      case "{}":
        assert.equal(Object.getPrototypeOf(v),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(v),[],path);
        assert.ok(!empty.has(v),path); empty.add(v); return;
      case "null": return assert.equal(v,null,path);
      case "undefined": return assert.equal(v,undefined,path);
      case "false": return assert.equal(v,false,path);
      case "true": return assert.equal(v,true,path);
      case '"***string***"': return assert.equal(v,"***string***",path);
      case "Number.NEGATIVE_INFINITY": return assert.equal(v,-Infinity,path);
      case 'Symbol("***symbol***")':
        assert.equal(typeof v,"symbol",path);
        return assert.equal(v.description,"***symbol***",path);
      default: assert.fail("unknown receiver in "+path);
    }
  }

  ops[kind] = new Proxy(ops[kind],{
    apply(fn,self,args) {
      const call=calls[cursor++];
      assert.ok(call,path);
      assert.equal(self,ops,path);
      assert.equal(args.length,call.args.length+1,path);
      checkReceiver(call,args[0]);
      for (let i=0;i<call.args.length;i++) {
        const key=call.args[i], arg=args[i+1];
        if (key === "poisoned") {
          if (!poison) {
            poison=arg;
            assert.deepEqual(Reflect.ownKeys(poison),["valueOf"],path);
            assert.equal(typeof poison.valueOf,"function",path);
            poison.valueOf = new Proxy(poison.valueOf,{
              apply() { assert.fail("unexpected valueOf in "+path); }
            });
          }
          assert.equal(arg,poison,path);
        } else {
          assert.ok(key === "0" || key === "0n",path);
          assert.equal(arg,key === "0" ? 0 : 0n,path);
        }
      }
      try { Reflect.apply(fn,self,args); }
      catch (e) {
        assert.equal(Object.getPrototypeOf(e),Type.prototype,path);
        assert.equal(e.constructor,Type,path);
        for (const {value:b} of blocks) {
          if (b === detachedBuffer) { assert.equal(b.detached,true,path); continue; }
          for (const byte of new Bytes(b)) assert.equal(byte,0,path);
        }
        throw e;
      }
      assert.fail("unexpected normal return in "+path);
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(cursor,calls.length,path);
    assert.equal(arrayIndex,arrays.length,path);
    assert.equal(blockIndex,blocks.length,path);
    if (transfer) { transfer(1); assert.equal(root,detachedBuffer,path); }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  const guard=guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  assert.equal(typeof ctx.Float16Array,"function",path);
  const checks=literalProbes(ctx,path);
  const clean=noFailure(ctx,path);
  const Type=ctx.TypeError;
  return result => {
    clean();
    assert.equal(result,undefined,path);
    const asyncMode=spec.kind === "waitAsync";
    if (asyncMode) checks.same("function",'The value of `typeof Atomics.waitAsync` is "function"');
    for (const call of spec.calls) checks.throws(Type,...(asyncMode ? [labels(call)] : []));
    checks.finish(spec.probes);
    guard.trace(row,mode,spec,source,fresh => extra(fresh,path,spec));
  };
}

export const atomicWaitReceiver = makeObserver(select(cases,core),monitor);
export const atomicWaitReceiverDetach = makeObserver(select(cases,detached),monitor);
