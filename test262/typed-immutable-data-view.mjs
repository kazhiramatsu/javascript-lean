import assert from "node:assert/strict";
import { immutableBufferVM } from "./immutable-buffer-vm.mjs";

const cases = new Map([
  ["test/built-ins/DataView/prototype/setBigInt64/immutable-buffer.js",{"sha256":"56cdcf10d011a38bdcb847e3050cd9474cb188d5b69db2a09eb8842c8b73e0cb","kind":"BigInt64","probes":3,"profile":"typedImmutableDataView","features":["DataView","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/DataView/prototype/setBigUint64/immutable-buffer.js",{"sha256":"4fd4cbbc4e8231c89df9f481c225880ddb5dcde323b4109ca126b00d14765581","kind":"BigUint64","probes":3,"profile":"typedImmutableDataView","features":["DataView","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/DataView/prototype/setFloat16/immutable-buffer.js",{"sha256":"00162c9b2592748b62d6b3d94972ee739b681dd66d16ec8c7a3fe43bc2968477","kind":"Float16","probes":3,"profile":"typedImmutableDataView","features":["DataView","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/DataView/prototype/setFloat32/immutable-buffer.js",{"sha256":"a2fd9e26782d18bc773552f6dcf81e75fca51e75bc39b36d194d6c81e7c3053e","kind":"Float32","probes":3,"profile":"typedImmutableDataView","features":["DataView","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/DataView/prototype/setFloat64/immutable-buffer.js",{"sha256":"eb85efc42d07963f10305010fdd6618e623639581227cd98e48c34bc3da194cf","kind":"Float64","probes":3,"profile":"typedImmutableDataView","features":["DataView","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/DataView/prototype/setInt16/immutable-buffer.js",{"sha256":"fcc82b6239bada584236bad7fff42c3473984cba0ff66f488f047414b730dcbe","kind":"Int16","probes":3,"profile":"typedImmutableDataView","features":["DataView","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/DataView/prototype/setInt32/immutable-buffer.js",{"sha256":"5de8c013491c7027103da2e87e374ea1d599bfdbfd2990901488666717775e27","kind":"Int32","probes":3,"profile":"typedImmutableDataView","features":["DataView","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/DataView/prototype/setInt8/immutable-buffer.js",{"sha256":"4fa88e4953f32996ad88450e97cf61cebcae23ac40285ebf66b7d97990f69dcc","kind":"Int8","probes":3,"profile":"typedImmutableDataView","features":["DataView","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/DataView/prototype/setUint16/immutable-buffer.js",{"sha256":"3ccf687f2ca20b5c37b7b657853f9f07c136d0169352f9b1e5de7280374a914d","kind":"Uint16","probes":3,"profile":"typedImmutableDataView","features":["DataView","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/DataView/prototype/setUint32/immutable-buffer.js",{"sha256":"dc586aa3bcf79b1a654e222d84b5d1a930e17e8d8aad378278bc7b7fa72f57d0","kind":"Uint32","probes":3,"profile":"typedImmutableDataView","features":["DataView","immutable-arraybuffer"],"includes":["compareArray.js"]}],
  ["test/built-ins/DataView/prototype/setUint8/immutable-buffer.js",{"sha256":"dde47025eb13ec3c5b41a229f81fd7ea3296e42b1e75795af9d21368cb14d598","kind":"Uint8","probes":3,"profile":"typedImmutableDataView","features":["DataView","immutable-arraybuffer"],"includes":["compareArray.js"]}]
]);

// The standard runner first executes each mode unchanged. Only the
// separate observation realm installs these proxies.
function instrument(ctx,spec,path) {
  const kind = spec.kind, big = kind.startsWith("Big");
  const getter = "get" + kind, setter = "set" + kind;
  const zero = big ? 0n : 0, one = big ? 1n : 1;
  const {ArrayBuffer:AB,DataView:DV,Uint8Array:Bytes,Array:List,TypeError:Fault} = ctx;
  const get = DV.prototype[getter], set = DV.prototype[setter];
  const apply = Reflect.apply;
  const events = [], checks = [];
  const offset = "byteOffset.valueOf", value = "value.valueOf";
  let original, locked, ordinary, old, fresh;
  function labels(array,expected) {
    assert.equal(Object.getPrototypeOf(array),List.prototype,path);
    assert.deepEqual([...array],expected,path);
  }
  function before(buffer,immutable) {
    assert.equal(Object.getPrototypeOf(buffer),AB.prototype,path);
    assert.equal(buffer.byteLength,8,path);
    assert.equal(buffer.detached,false,path);
    assert.equal(buffer.resizable,false,path);
    assert.equal(buffer.immutable,immutable,path);
    assert.deepEqual([...new Bytes(buffer)],Array(8).fill(0),path);
  }
  AB.prototype.transferToImmutable = new Proxy(AB.prototype.transferToImmutable,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      before(self,false);
      original = self;
      locked = apply(fn,self,args);
      assert.notEqual(original,locked,path);
      assert.equal(original.detached,true,path);
      assert.equal(original.byteLength,0,path);
      before(locked,true);
      events.push("transfer");
      return locked;
    }
  });
  DV.prototype[getter] = new Proxy(get,{apply(fn,self,args) {
    assert.equal(args.length,1,path);
    assert.equal(args[0],ctx.byteOffset,path);
    assert.equal(Object.getPrototypeOf(self),DV.prototype,path);
    assert.equal(self.byteOffset,0,path);
    assert.equal(self.byteLength,8,path);
    if (self === ctx.view) {
      assert.equal(ctx.iab,locked,path);
      assert.equal(self.buffer,locked,path);
      old = ctx.calls;
      labels(old,[]);
      events.push("left");
    } else {
      ordinary = self;
      assert.notEqual(ordinary.buffer,locked,path);
      assert.notEqual(ordinary.buffer,original,path);
      before(ordinary.buffer,false);
      assert.equal(old,ctx.calls,path);
      labels(old,[offset]);
      events.push("right");
    }
    const result = apply(fn,self,args);
    assert.equal(result,zero,path);
    labels(old,self === ctx.view ? [offset] : [offset,offset]);
    return result;
  }});
  DV.prototype[setter] = new Proxy(set,{apply(fn,self,args) {
    assert.equal(self,ctx.view,path);
    assert.equal(self.buffer,locked,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctx.byteOffset,path);
    assert.equal(args[1],ctx.value,path);
    assert.equal(fresh,ctx.calls,path);
    labels(fresh,[]);
    events.push("write");
    try {
      apply(fn,self,args);
    } catch (err) {
      assert.equal(Object.getPrototypeOf(err),Fault.prototype,path);
      assert.equal(err.constructor,Fault,path);
      assert.equal(fresh,ctx.calls,path);
      labels(fresh,[]);
      before(locked,true);
      events.push("typeError");
      throw err;
    }
    assert.fail(path+" setter completed normally");
  }});
  for (const name of ["sameValue","throws","compareArray"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{apply(fn,self,args) {
      events.push(name);
      if (name === "sameValue") {
        assert.equal(args[0],zero,path);
        assert.equal(args[1],zero,path);
        assert.equal(ctx.calls,old,path);
        labels(old,[offset,offset]);
      } else if (name === "throws") {
        assert.equal(args[0],Fault,path);
        assert.equal(typeof args[1],"function",path);
        fresh = ctx.calls;
        assert.notEqual(old,fresh,path);
        labels(fresh,[]);
      } else {
        assert.equal(args[0],fresh,path);
        assert.notEqual(args[0],args[1],path);
        labels(fresh,[]);
        labels(args[1],[]);
      }
      const result = apply(fn,self,args);
      assert.equal(result,undefined,path);
      checks.push(name);
      return result;
    }});
  }
  return () => {
    assert.deepEqual(events,["transfer","left","right","sameValue","throws",
      "write","typeError","compareArray"],path);
    assert.deepEqual(checks,["sameValue","throws","compareArray"],path);
    assert.equal(ctx.calls,fresh,path);
    labels(fresh,[]);
    labels(old,[offset,offset]);
    before(locked,true);
    before(ordinary.buffer,false);
    // A separate positive control beyond the source completion. The
    // same two valueOf methods must remain live and ordered.
    assert.equal(apply(set,ordinary,[ctx.byteOffset,ctx.value]),undefined,path);
    assert.equal(ctx.calls,fresh,path);
    labels(fresh,[offset,value]);
    labels(old,[offset,offset]);
    assert.equal(apply(get,ordinary,[0]),one,path);
    assert.equal(apply(get,ctx.view,[0]),zero,path);
    before(locked,true);
    assert.equal(original.detached,true,path);
    return checks.length;
  };
}

export const { identify:typedImmutableDataViewProfile, metadata:typedImmutableDataViewMetadata,
  observe:observeTypedImmutableDataView } = immutableBufferVM(import.meta.url,cases,instrument);
