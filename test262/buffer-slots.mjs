import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { detachHost } from "./realm.mjs";
import { pinned, select, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/ArrayBuffer/prototype/byteLength/detached-buffer.js",{"sha256":"9ebabe2074989536a5e218fd5f1d8ec542476a6b6a1bf5ebe67a0b1b548034da","profile":"bufferSlotsDetach","kind":"read","field":"byteLength","shared":false,"detach":1,"groups":[[1]],"type":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/byteLength/invoked-as-accessor.js",{"sha256":"f01d9958f2a6d4787e84dd7ca43d22bacd2469694292be09e19f697d86f92c2b","profile":"bufferSlots","kind":"prototype","field":"byteLength","shared":false,"detach":0,"type":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/byteLength/invoked-as-func.js",{"sha256":"3af3a4203730d35248a17341e93933e99ccf89b8d2089e985f136a10788314f3","profile":"bufferSlots","kind":"unbound","field":"byteLength","shared":false,"detach":0,"type":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/byteLength/return-bytelength.js",{"sha256":"ac5e351a69517d35713acd517cff1469d4ac9ccaf2b47791c527d07410bc5f3b","profile":"bufferSlots","kind":"read","field":"byteLength","shared":false,"detach":0,"groups":[[0],[42]],"type":false,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/byteLength/this-has-no-typedarrayname-internal.js",{"sha256":"49be8be10b4b4ceb56abb72775e0630e34584ce8c96914cdd8c417c626429795","profile":"bufferSlots","kind":"objects","field":"byteLength","shared":false,"detach":0,"type":false,"probes":4}],
  ["test/built-ins/ArrayBuffer/prototype/byteLength/this-is-not-object.js",{"sha256":"0db278b74746053d94762116bab424242f97fedb2c9e3255b1f04da6c43c2bc8","profile":"bufferSlots","kind":"primitive","field":"byteLength","shared":false,"detach":0,"type":false,"probes":7}],
  ["test/built-ins/ArrayBuffer/prototype/byteLength/this-is-sharedarraybuffer.js",{"sha256":"c42b7a1eb13c2b3a35939248643ed805969067a9f6de498ede1296c410467866","profile":"bufferSlots","kind":"foreign","field":"byteLength","shared":false,"detach":0,"type":false,"probes":2,"copy":"inside"}],
  ["test/built-ins/ArrayBuffer/prototype/detached/detached-buffer-resizable.js",{"sha256":"f2e9985921edef93d99387e081f48d05518df1cd8af635255474e8b30fab090c","profile":"bufferSlotsDetach","kind":"read","field":"detached","shared":false,"detach":3,"groups":[[0,0],[0,23],[42,42]],"type":false,"probes":6}],
  ["test/built-ins/ArrayBuffer/prototype/detached/detached-buffer.js",{"sha256":"b7013905e023fcf2b06933ddd71c65d2b0cbc3dd82be922815595aba6bc2cf04","profile":"bufferSlotsDetach","kind":"read","field":"detached","shared":false,"detach":1,"groups":[[1]],"type":false,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/detached/invoked-as-accessor.js",{"sha256":"d27a9d4afba6c0a48ef25fc8382c23f976bf3d8959fc0f39037a1c9b3bd4c86e","profile":"bufferSlots","kind":"prototype","field":"detached","shared":false,"detach":0,"type":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/detached/invoked-as-func.js",{"sha256":"1ed4ef567d78dc415e3baa43a1da4c863af15d980dd47d7c986ad6b31e060cc0","profile":"bufferSlots","kind":"unbound","field":"detached","shared":false,"detach":0,"type":true,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/detached/this-has-no-arraybufferdata-internal.js",{"sha256":"81767035d1060fa68d336a2065fd501f2f3f069c4a87b1f57c1bb2d27e48b0cd","profile":"bufferSlots","kind":"objects","field":"detached","shared":false,"detach":0,"type":true,"probes":5}],
  ["test/built-ins/ArrayBuffer/prototype/detached/this-is-not-object.js",{"sha256":"9a4ff1a2f275e62f05ec2805eba8e7d30b1f7c7ece2b31c6a474900f1e0f9dcd","profile":"bufferSlots","kind":"primitive","field":"detached","shared":false,"detach":0,"type":true,"probes":8}],
  ["test/built-ins/ArrayBuffer/prototype/detached/this-is-sharedarraybuffer-resizable.js",{"sha256":"de1ed7028df3c5092d5c1e6a56cd9fddc3ea912ce59e94af68a13075e5035d02","profile":"bufferSlots","kind":"foreign","field":"detached","shared":false,"detach":0,"type":true,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/detached/this-is-sharedarraybuffer.js",{"sha256":"9c2449719ee9503ee1cbac4dc7a75cce6efc816291f294cb5d7456ce47eb9ddb","profile":"bufferSlots","kind":"foreign","field":"detached","shared":false,"detach":0,"type":true,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/maxByteLength/detached-buffer.js",{"sha256":"f774d0c4dcb76a812139d408c957964d266dc1c36084fbbaecf010fc1335d94c","profile":"bufferSlotsDetach","kind":"read","field":"maxByteLength","shared":false,"detach":1,"groups":[[1]],"type":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/maxByteLength/invoked-as-accessor.js",{"sha256":"243ae98fc96741064e17ecfd903dce83c3e307f12376b7fd6b9af2ccbcb5d186","profile":"bufferSlots","kind":"prototype","field":"maxByteLength","shared":false,"detach":0,"type":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/maxByteLength/invoked-as-func.js",{"sha256":"8b7a5d0d65b68af1b83423fe7abf0da558298839bf7ad56fb02a82c1cb88930a","profile":"bufferSlots","kind":"unbound","field":"maxByteLength","shared":false,"detach":0,"type":true,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/maxByteLength/return-maxbytelength-non-resizable.js",{"sha256":"c22fd8b02a4f9ceddc1210ef1e78172d5cdbb370cf9da950748a07dc3e92d870","profile":"bufferSlots","kind":"read","field":"maxByteLength","shared":false,"detach":0,"groups":[[0],[42]],"type":false,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/maxByteLength/return-maxbytelength-resizable.js",{"sha256":"04f6098dcf6b9f94414b7b36bd183ee6612a6ca1b288422cc5520dfcd8f1f62f","profile":"bufferSlots","kind":"read","field":"maxByteLength","shared":false,"detach":0,"groups":[[0,0],[0,23],[42,42]],"type":false,"probes":3}],
  ["test/built-ins/ArrayBuffer/prototype/maxByteLength/this-has-no-arraybufferdata-internal.js",{"sha256":"18ea9bccfb6e05b5e03f298d0c287ec46db858899021eda1ede6606277e40182","profile":"bufferSlots","kind":"objects","field":"maxByteLength","shared":false,"detach":0,"type":true,"probes":5}],
  ["test/built-ins/ArrayBuffer/prototype/maxByteLength/this-is-not-object.js",{"sha256":"bff1d295b332bdeeb03fa7cd70dbd63970ab6fed15eb488537d51e617bc913ea","profile":"bufferSlots","kind":"primitive","field":"maxByteLength","shared":false,"detach":0,"type":true,"probes":8}],
  ["test/built-ins/ArrayBuffer/prototype/maxByteLength/this-is-sharedarraybuffer.js",{"sha256":"4ee613d2d07777dfab3ef79b18bf51b203d8ee1c02787ef67ec1dc69bee32e8b","profile":"bufferSlots","kind":"foreign","field":"maxByteLength","shared":false,"detach":0,"type":true,"probes":3,"copy":"outside"}],
  ["test/built-ins/ArrayBuffer/prototype/resizable/detached-buffer.js",{"sha256":"6cb0a2b0cca72c152e26f5acabfdad1c584c3baed62cde78e78f0939ada2c71b","profile":"bufferSlotsDetach","kind":"read","field":"resizable","shared":false,"detach":2,"groups":[[1],[1,1]],"type":false,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/resizable/invoked-as-accessor.js",{"sha256":"dd579378b1b99fe2afec1935c61f5ed588a0b17017e5347a826cedfb89de3f02","profile":"bufferSlots","kind":"prototype","field":"resizable","shared":false,"detach":0,"type":false,"probes":1}],
  ["test/built-ins/ArrayBuffer/prototype/resizable/invoked-as-func.js",{"sha256":"5f4286e3b5c1f35366d46214ab6ab539b4b0c76242c527310b08efd6c0be9439","profile":"bufferSlots","kind":"unbound","field":"resizable","shared":false,"detach":0,"type":true,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/resizable/return-resizable.js",{"sha256":"617861b08128a71622eddd7587b0572fef626ff01d02a0b2c897ab959a392ffc","profile":"bufferSlots","kind":"read","field":"resizable","shared":false,"detach":0,"groups":[[1],[1,1]],"type":false,"probes":2}],
  ["test/built-ins/ArrayBuffer/prototype/resizable/this-has-no-arraybufferdata-internal.js",{"sha256":"72a98974e2605329cab5dc6b46b5b85a3850fc091a7ade1bf18d934537659ae3","profile":"bufferSlots","kind":"objects","field":"resizable","shared":false,"detach":0,"type":true,"probes":5}],
  ["test/built-ins/ArrayBuffer/prototype/resizable/this-is-not-object.js",{"sha256":"d8ef7bf52f197a79d5e632f1c54a31b20b7ec75c93cc033538198c166f148b16","profile":"bufferSlots","kind":"primitive","field":"resizable","shared":false,"detach":0,"type":true,"probes":8}],
  ["test/built-ins/ArrayBuffer/prototype/resizable/this-is-sharedarraybuffer.js",{"sha256":"17b6a04803a63d2b6fde9fd8a8ad24457fccd3536a756cb66b154683cf4cd637","profile":"bufferSlots","kind":"foreign","field":"resizable","shared":false,"detach":0,"type":true,"probes":3,"copy":"outside"}],
  ["test/built-ins/SharedArrayBuffer/prototype/byteLength/invoked-as-accessor.js",{"sha256":"171e1de40cd43dd83f7413eedd3cc472fbb94aa7fc5d50027011870c2f836304","profile":"bufferSlots","kind":"prototype","field":"byteLength","shared":true,"detach":0,"type":false,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/byteLength/invoked-as-func.js",{"sha256":"828ac0d5af5298664a9e5639546ca34a63304eb2c3ab7e131836e0330b11ee2f","profile":"bufferSlots","kind":"unbound","field":"byteLength","shared":true,"detach":0,"type":false,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/byteLength/return-bytelength.js",{"sha256":"f22fec7bad2b846ef19471444139655bbb3a3da9893171925033f924ab7577a2","profile":"bufferSlots","kind":"read","field":"byteLength","shared":true,"detach":0,"groups":[[0],[42]],"type":false,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/prototype/byteLength/this-has-no-typedarrayname-internal.js",{"sha256":"71749617fea4131435ab7a84fa874c6881cb3aa84e88dff8b8400079c4fe7a05","profile":"bufferSlots","kind":"objects","field":"byteLength","shared":true,"detach":0,"type":false,"probes":4,"typedShared":true}],
  ["test/built-ins/SharedArrayBuffer/prototype/byteLength/this-is-arraybuffer.js",{"sha256":"f52e600ab892e45dd33128a6faa63a9d17fadf37e7d93933b48c6ec5121ddf5c","profile":"bufferSlots","kind":"foreign","field":"byteLength","shared":true,"detach":0,"type":false,"probes":1,"local":true}],
  ["test/built-ins/SharedArrayBuffer/prototype/byteLength/this-is-not-object.js",{"sha256":"6079fe2d2efda1ac464ac63d96ef2b4ce2f41fd275075b1aa2442b103dc7c9ec","profile":"bufferSlots","kind":"primitive","field":"byteLength","shared":true,"detach":0,"type":false,"probes":7}],
  ["test/built-ins/SharedArrayBuffer/prototype/growable/invoked-as-accessor.js",{"sha256":"24c1f62f2a4af1d15034a3afc98d2921663a9a0307ee9dab8e5880416dc59c46","profile":"bufferSlots","kind":"prototype","field":"growable","shared":true,"detach":0,"type":false,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/growable/invoked-as-func.js",{"sha256":"8ec8e035fe4f5d3ee5927fa4aba999b5dd3e0093c95b8fce6a81c421c9204e12","profile":"bufferSlots","kind":"unbound","field":"growable","shared":true,"detach":0,"type":true,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/prototype/growable/return-growable.js",{"sha256":"9176c1f26e285b904740c08f6bd5d85bdfd37db7041b9ece4df0697bce893582","profile":"bufferSlots","kind":"read","field":"growable","shared":true,"detach":0,"groups":[[1],[1,1]],"type":false,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/prototype/growable/this-has-no-arraybufferdata-internal.js",{"sha256":"5c9ef3e4def8d09ce832ce1ee02bdcbcdf4b27a865bb15ef98c0cca767fcf5c0","profile":"bufferSlots","kind":"objects","field":"growable","shared":true,"detach":0,"type":true,"probes":5}],
  ["test/built-ins/SharedArrayBuffer/prototype/growable/this-is-arraybuffer.js",{"sha256":"95c69208141ec485a8dbea3d195a34e3bdef3541645f10a04b01c83532e221b4","profile":"bufferSlots","kind":"foreign","field":"growable","shared":true,"detach":0,"type":true,"probes":3,"copy":"outside"}],
  ["test/built-ins/SharedArrayBuffer/prototype/growable/this-is-not-object.js",{"sha256":"81a3fae6aace9686d18603903d233d54e1916cf8332f99408b43698d18fe6cd4","profile":"bufferSlots","kind":"primitive","field":"growable","shared":true,"detach":0,"type":true,"probes":8}],
  ["test/built-ins/SharedArrayBuffer/prototype/maxByteLength/invoked-as-accessor.js",{"sha256":"54b9e1423acb2716e391fa5929d28568d804154f8d836e7acd5a11bf7214098d","profile":"bufferSlots","kind":"prototype","field":"maxByteLength","shared":true,"detach":0,"type":false,"probes":1}],
  ["test/built-ins/SharedArrayBuffer/prototype/maxByteLength/invoked-as-func.js",{"sha256":"1a20dbce226a20657ef08e87d9b552e4652455c22ac789fa2159cfe7120c2c74","profile":"bufferSlots","kind":"unbound","field":"maxByteLength","shared":true,"detach":0,"type":true,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/prototype/maxByteLength/return-maxbytelength-growable.js",{"sha256":"4030f3478e3b2296cbb043261ff5bff46f4ab6a8f6847109d98faf4347c82789","profile":"bufferSlots","kind":"read","field":"maxByteLength","shared":true,"detach":0,"groups":[[0,0],[0,23],[42,42]],"type":false,"probes":3}],
  ["test/built-ins/SharedArrayBuffer/prototype/maxByteLength/return-maxbytelength-non-growable.js",{"sha256":"98e595a5afa0b35b00e22b970c7829844537bba708802e06ff98707eb00294e5","profile":"bufferSlots","kind":"read","field":"maxByteLength","shared":true,"detach":0,"groups":[[0],[42]],"type":false,"probes":2}],
  ["test/built-ins/SharedArrayBuffer/prototype/maxByteLength/this-has-no-arraybufferdata-internal.js",{"sha256":"55594da4962cde24f376a63580533b81ec582afaaa9be494237719e17071b389","profile":"bufferSlots","kind":"objects","field":"maxByteLength","shared":true,"detach":0,"type":true,"probes":5}],
  ["test/built-ins/SharedArrayBuffer/prototype/maxByteLength/this-is-arraybuffer.js",{"sha256":"7f7bc47301c1d8c016ceac9d53f74ae360728a5616bf9fb6c5daf56758770df7","profile":"bufferSlots","kind":"foreign","field":"maxByteLength","shared":true,"detach":0,"type":true,"probes":3,"copy":"outside"}],
  ["test/built-ins/SharedArrayBuffer/prototype/maxByteLength/this-is-not-object.js",{"sha256":"f905474a9911db1285def2b00e5c515b10a32cd58853fe0337e4d29436611ed5","profile":"bufferSlots","kind":"primitive","field":"maxByteLength","shared":true,"detach":0,"type":true,"probes":8}],
]);

const core = "bufferSlots", detached = core+"Detach";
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

function groupName(spec,index) {
  if (spec.groups.length === 1) return "ab";
  return (spec.field === "growable" ? "sab" : "ab") + (index+1);
}

function readings(spec) {
  const out = [];
  let transferred = 0;
  spec.groups.forEach(([length,limit],i) => {
    const name = groupName(spec,i);
    const flexible = limit !== undefined;
    const record = (gone,message) => {
      const value = {
        detached: gone,
        byteLength: gone ? 0 : length,
        maxByteLength: gone ? 0 : (limit ?? length),
        resizable: flexible, growable: flexible
      }[spec.field];
      out.push({name,value,transferred,messages:message ? [message] : []});
    };
    if (spec.field === "detached") {
      const description = "Resizable ArrayBuffer with maxByteLength of "+limit;
      record(false, flexible && description+" is not detached");
      transferred++;
      record(true, flexible && description+" is now detached");
    } else {
      if (spec.detach) transferred++;
      record(Boolean(spec.detach), spec.detach && spec.field === "byteLength" &&
          "The value of ab.byteLength is 0");
    }
  });
  assert.equal(transferred,spec.detach);
  return out;
}

const primitiveLabels = ["undefined","null","42","a string","true","false","a Symbol"];
function labels(spec) {
  if (spec.kind === "objects") return [[],[],[],[]];
  if (spec.kind === "primitive") return primitiveLabels.map(name => ["this is "+name]);
  if (spec.kind === "foreign") {
    const message = spec.shared ? "\x60this\x60 cannot be an ArrayBuffer" :
      "\x60this\x60 cannot be a SharedArrayBuffer";
    return spec.copy ? [[message],[message]] : [[message]];
  }
  return [[]];
}

// All reads used to check the terminal slots bypass the auxiliary wrappers.
// A zero-length live buffer is checked independently of its detached status.
function environment(ctx,path,spec) {
  const proto = ctx.ArrayBuffer.prototype, sharedProto = ctx.SharedArrayBuffer.prototype;
  const owner = spec.shared ? sharedProto : proto;
  const {TypeError,Int8Array,DataView,Array:RealmArray,Object:RealmObject} = ctx;
  const access = (p,k) => Object.getOwnPropertyDescriptor(p,k).get;
  const readers = [proto,sharedProto].map((p,index) => ({
    length:access(p,"byteLength"), maximum:access(p,"maxByteLength"),
    flexible:access(p,index ? "growable" : "resizable")
  }));
  const original = Object.getOwnPropertyDescriptor(owner,spec.field);
  const gone = access(proto,"detached");
  function block(data,shared,n,max,detached) {
    assert.equal(Object.getPrototypeOf(data),shared ? sharedProto : proto,path);
    const r = readers[Number(shared)];
    assert.equal(Reflect.apply(r.length,data,[]),detached ? 0 : n,path);
    assert.equal(Reflect.apply(r.maximum,data,[]),detached ? 0 : (max ?? n),path);
    assert.equal(Reflect.apply(r.flexible,data,[]),max !== undefined,path);
    if (!shared) assert.equal(Reflect.apply(gone,data,[]),detached,path);
  }
  function target(getter,local) {
    if (spec.kind === "read") {
      const seen = new Set();
      spec.groups.forEach(([n,max],i) => {
        const x = ctx[groupName(spec,i)];
        assert.equal(seen.has(x),false,path);
        seen.add(x);
        assert.equal(Object.hasOwn(x,spec.field),false,path);
        block(x,spec.shared,n,max,spec.detach > 0);
      });
      return;
    }
    if (spec.kind !== "prototype") assert.equal(ctx.getter,getter,path);
    if (spec.kind === "foreign") {
      if (spec.local) assert.equal(Object.hasOwn(ctx,"ab"),false,path);
      const x = spec.local ? local : (spec.shared ? ctx.ab : ctx.sab);
      if (!spec.local) {
        assert.deepEqual({...ctx[spec.field]}, {...original,get:getter},path);
      }
      // The first, uninstrumented execution has no public binding for the local buffer.
      if (spec.local && !x) return;
      block(x,!spec.shared,4,undefined,false);
      const own = Object.getOwnPropertyDescriptor(x,spec.field);
      if (spec.copy) assert.deepEqual(own,{...original,get:getter},path);
      else assert.equal(own,undefined,path);
    }
    if (spec.kind === "objects") {
      assert.equal(Object.getPrototypeOf(ctx.ta),Int8Array.prototype,path);
      assert.equal(Object.getPrototypeOf(ctx.dv),DataView.prototype,path);
      assert.equal(ctx.ta.length,8,path);
      assert.equal(ctx.dv.byteLength,8,path);
      assert.equal(ctx.dv.byteOffset,0,path);
      assert.notEqual(ctx.ta.buffer,ctx.dv.buffer,path);
      block(ctx.ta.buffer,Boolean(spec.typedShared),8,undefined,false);
      block(ctx.dv.buffer,spec.shared,8,undefined,false);
    }
    if (spec.kind === "primitive") {
      assert.equal(typeof ctx.s,"symbol",path);
      assert.equal(ctx.s.description,"s",path);
    }
  }
  return {owner,original,TypeError,RealmObject,RealmArray,target};
}

// Only the second run interposes on accessors and the descriptor write.
// No host assertion is made in the throwing thunk. Check the observations
// after the original test finishes, so an assertion cannot discharge it.
function traced(ctx,path,spec) {
  const env = environment(ctx,path,spec);
  const {owner,original,TypeError,RealmObject,RealmArray} = env;
  const checkDetach = spec.detach ? detachHost(ctx) : undefined;
  const readLog = spec.kind === "read" ? readings(spec) : [];
  const calls = [], installs = [];
  let guarded = false;
  if (spec.kind !== "read") {
    ctx.assert.throws = new Proxy(ctx.assert.throws,{
      apply(fn,self,args) {
        guarded = true;
        try { return Reflect.apply(fn,self,args); }
        finally { guarded = false; }
      }
    });
  }
  const getter = new Proxy(original.get,{
    apply(fn,self,args) {
      // Detachment checks are limited to direct reads, never a throwing thunk.
      if (checkDetach) checkDetach(readLog[calls.length].transferred);
      const event = {self,arity:args.length,guarded,installs:installs.length};
      calls.push(event);
      try {
        event.value = Reflect.apply(fn,self,args);
        return event.value;
      } catch (e) {
        event.error = e;
        throw e;
      }
    }
  });
  Object.defineProperty(owner,spec.field,{...original,get:getter});
  if (spec.copy) {
    RealmObject.defineProperties = new Proxy(RealmObject.defineProperties,{
      apply(fn,self,args) {
        const at = calls.length;
        const result = Reflect.apply(fn,self,args);
        installs.push({at,guarded,result,self,args:[...args]});
        return result;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    checkDetach?.(spec.detach);
    assert.equal(installs.length,spec.copy ? 1 : 0,path);
    assert.equal(calls.length,spec.probes-Number(spec.type),path);
    for (const event of calls) {
      assert.equal(event.arity,0,path);
      assert.equal(event.guarded,spec.kind !== "read",path);
      if (spec.kind !== "read") {
        assert.equal(Object.hasOwn(event,"value"),false,path);
        assert.equal(Object.getPrototypeOf(event.error),TypeError.prototype,path);
        assert.equal(event.error.constructor,TypeError,path);
      }
    }
    if (spec.kind === "read") {
      for (const [i,test] of readLog.entries()) {
        assert.equal(calls[i].self,ctx[test.name],path);
        assert.equal(calls[i].value,test.value,path);
        assert.equal(Object.hasOwn(calls[i],"error"),false,path);
      }
    } else if (spec.kind === "unbound") {
      assert.equal(calls[0].self,undefined,path);
    } else if (spec.kind === "prototype") {
      assert.equal(calls[0].self,owner,path);
    } else if (spec.kind === "primitive") {
      [undefined,null,42,"1",true,false,ctx.s].forEach((v,i) => assert.equal(calls[i].self,v,path));
    } else if (spec.kind === "objects") {
      assert.equal(Object.getPrototypeOf(calls[0].self),RealmObject.prototype,path);
      assert.deepEqual(Reflect.ownKeys(calls[0].self),[],path);
      assert.equal(Object.getPrototypeOf(calls[1].self),RealmArray.prototype,path);
      assert.equal(Array.isArray(calls[1].self),true,path);
      assert.equal(calls[1].self.length,0,path);
      assert.equal(calls[2].self,ctx.ta,path);
      assert.equal(calls[3].self,ctx.dv,path);
    } else {
      assert.equal(spec.kind,"foreign",path);
      const buffer = spec.local ? calls[0].self : (spec.shared ? ctx.ab : ctx.sab);
      assert.ok(buffer,path);
      for (const [i,call] of calls.entries()) {
        assert.equal(call.self,buffer,path);
        assert.equal(call.installs,i,path);
      }
      if (spec.copy) {
        const write = installs[0];
        assert.equal(write.at,1,path);
        assert.equal(write.guarded,spec.copy === "inside",path);
        assert.equal(write.self,RealmObject,path);
        assert.equal(write.args.length,2,path);
        assert.equal(write.args[0],buffer,path);
        assert.equal(write.result,buffer,path);
        assert.deepEqual(Reflect.ownKeys(write.args[1]),[spec.field],path);
        assert.equal(write.args[1][spec.field],ctx[spec.field],path);
      }
    }
    env.target(getter,spec.local ? calls[0].self : undefined);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  const guard = guards.get(spec.profile);
  guard.requireSource(row,spec,source);
  const env = environment(ctx,path,spec);
  const checks = literalProbes(ctx,path);
  return result => {
    assert.equal(result,undefined,path);
    if (spec.kind === "read") {
      for (const test of readings(spec)) checks.same(test.value,...test.messages);
    } else {
      if (spec.type) checks.same("function");
      for (const message of labels(spec)) checks.throws(env.TypeError,...message);
    }
    checks.finish(spec.probes);
    env.target(env.original.get);
    guard.trace(row,mode,spec,source,fresh => traced(fresh,path,spec));
  };
}

export const bufferSlots = makeObserver(select(cases,core),monitor);
export const bufferSlotsDetach = makeObserver(select(cases,detached),monitor);
