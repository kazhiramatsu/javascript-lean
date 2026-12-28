import assert from "node:assert/strict";

const cases = new Map([
  ["test/language/statements/for-in/order-after-define-property.js",{"sha256":"7b289bce611e5c556a5e22b01f5d7a0e7bf6362fa181b8f7d291ee9880e23b8f","kind":"redefine","probes":2,"expected":["a","b"]}],
  ["test/language/statements/for-in/order-enumerable-shadowed.js",{"sha256":"ec18faf83ca1c5287322b6be359b3fb2ed4aaf924773e78a5f9563af1e888a2e","kind":"shadow","probes":1,"expected":["p1"]}],
  ["test/language/statements/for-in/order-property-added.js",{"sha256":"6c782170cdcecdddd8d2f3909fcba5952ab9f771816d2d81857efdd20e975e94","kind":"added","probes":1,"expected":["p1","p2","p3"]}],
  ["test/language/statements/for-in/order-property-on-prototype.js",{"sha256":"ff70baa1fee3322635098bbeecd453e4c39c31ae48be95e0e5d686175fb48cde","kind":"proto","probes":1,"expected":["p1","p2","p3","p4"]}],
  ["test/language/statements/for-in/order-simple-object.js",{"sha256":"8d4691493e5e8cba56dea11bc8ba876a03f1d07aee22065475fea3b334e6063b","kind":"reinsert","probes":1,"expected":["0","1","2","p2","p4","p1"]}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForInOrder,
};

function monitorForInOrder(ctx,row,mode,spec) {
  const {path} = row;
  assert.equal(spec,cases.get(path),path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  const {kind,expected,probes} = spec;
  const seen = [];
  const keysOf = index => kind === "redefine" ? (index === 0 ? "objKeys" : "arrKeys") : "keys";
  function array(xs,want) {
    assert.ok(Array.isArray(xs),path);
    assert.equal(xs.length,want.length,path);
    for (let i=0;i<want.length;i++) {
      assert.ok(Object.hasOwn(xs,i),path);
      assert.equal(xs[i],want[i],path);
    }
  }
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,receiver,args) {
      assert.ok(seen.length < probes,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx[keysOf(seen.length)],path);
      assert.notEqual(args[0],args[1],path);
      array(args[0],expected);
      array(args[1],expected);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      seen.push(args[0]);
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(seen.length,probes,path);
    for (const [i,keys] of seen.entries()) {
      assert.equal(ctx[keysOf(i)],keys,path);
      array(keys,expected);
    }
    if (kind === "redefine") {
      assert.notEqual(seen[0],seen[1],path);
      assert.equal(ctx.objKey,"b",path);
      assert.equal(ctx.arrKey,"b",path);
      assert.equal(ctx.obj.a,11,path);
      assert.equal(ctx.obj.b,2,path);
      assert.equal(ctx.arr.b,2,path);
      assert.ok(Array.isArray(ctx.arr),path);
      assert.equal(ctx.arr.length,0,path);
      array(Object.getOwnPropertyNames(ctx.obj),["a","b"]);
      array(Object.getOwnPropertyNames(ctx.arr),["length","a","b"]);
      const d = Object.getOwnPropertyDescriptor(ctx.arr,"a");
      assert.equal(typeof d.get,"function",path);
      assert.equal(d.set,undefined,path);
      assert.equal(d.enumerable,true,path);
      assert.equal(d.configurable,true,path);
    } else {
      assert.equal(ctx.key,expected.at(-1),path);
      if (kind === "shadow" || kind === "proto") {
        assert.equal(Object.getPrototypeOf(ctx.o),ctx.proto,path);
      }
      if (kind === "shadow") {
        const d = Object.getOwnPropertyDescriptor(ctx.o,"p2");
        assert.equal(d.value,"p1",path);
        assert.equal(d.enumerable,false,path);
        assert.equal(d.configurable,false,path);
        assert.equal(d.writable,false,path);
        assert.equal(ctx.proto.p2,"p2",path);
      } else if (kind === "proto") {
        assert.ok(!Object.hasOwn(ctx.o,"p4"),path);
        assert.equal(ctx.proto.p4,"p4",path);
      } else if (kind === "added") {
        assert.ok(Object.hasOwn(ctx.o,"p4"),path);
        assert.equal(ctx.o.p4,"p4",path);
        array(Object.keys(ctx.o),["p1","p2","p3","p4"]);
      } else {
        assert.ok(!Object.hasOwn(ctx.o,"p3"),path);
        array(Object.keys(ctx.o),expected);
      }
    }
  };
}
