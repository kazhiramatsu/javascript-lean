import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/expressions/class/elements/private-field-as-async-arrow-function.js",{"sha256":"c7eac42de760e03a0155e420e1f9c431adcf72da0fa1ffb762ade41cc8320990","kind":"arrow","probes":1}],
  ["test/language/expressions/class/elements/private-field-as-async-function.js",{"sha256":"6bcb22db30a5dca98991f5d8e2ec69f14058cfe7ca9f0032e90c891b4d3102fd","kind":"field","probes":1}],
  ["test/language/expressions/class/elements/private-methods/prod-private-async-generator.js",{"sha256":"342475b4340ae4009b87dd1583f482a2d40706232fa9dffd02ddf3e954d927e5","kind":"generator","probes":26}],
  ["test/language/expressions/class/elements/private-methods/prod-private-async-method.js",{"sha256":"01662a2949c8fb104b87224326946493e9d4dff4147177215f983fe67b29b55f","kind":"method","probes":23}],
  ["test/language/statements/class/elements/private-field-as-async-arrow-function.js",{"sha256":"34f63dd234de5bccd2d9015c1617c87c1a257be0b7b4d3b9bf82c6c811f1082a","kind":"arrow","probes":1}],
  ["test/language/statements/class/elements/private-field-as-async-function.js",{"sha256":"62ea6dfb381c63cab595a209a2ad1300d9491be1a8b47fd2145d99ec95c3ad2b","kind":"field","probes":1}],
  ["test/language/statements/class/elements/private-methods/prod-private-async-generator.js",{"sha256":"f6a9cd3b1ab888530690a79267bf09e84be8e4792790c132f23e8d734428383f","kind":"generator","probes":26}],
  ["test/language/statements/class/elements/private-methods/prod-private-async-method.js",{"sha256":"c6fc19b6182e8ddc82e7047cb7d442391bbf028b569fbafe84434a23f30571c2","kind":"method","probes":23}],
]);

export function privateCallMetadata(row,profile,source) {
  if (profile !== "asyncPrivateCall") return null;
  const item = cases.get(row.path);
  assert.ok(item,row.path);
  assert.equal(row.sha256,item.sha256,row.path);
  assert.equal(createHash("sha256").update(source).digest("hex"),item.sha256,row.path);
  assert.deepEqual(row.modes,["sloppy","strict"],row.path);
  assert.deepEqual(row.flags,["generated","async"],row.path);
  assert.deepEqual(row.includes,[],row.path);
  return item;
}

function read(ctx,code) {
  return new Script(code,{filename:"async-private-readback.js"})
    .runInContext(ctx,{timeout:1000});
}

export function monitorPrivateCall(ctx,path,spec) {
  const gen = spec.kind === "generator";
  const method = gen || spec.kind === "method";
  const [proto,asyncProto,genProto,promiseProto,typeError] =
    read(ctx,"[Object.prototype,Object.getPrototypeOf(async function(){}),"+
      "Object.getPrototypeOf(async function*(){}),Promise.prototype,TypeError]");
  const log = [];
  function trace(obj,k) {
    obj[k] = new Proxy(obj[k],{
      apply(fn,self,args) {
        log.push({k,args:[...args]});
        return Reflect.apply(fn,self,args);
      }
    });
  }
  trace(ctx.assert,"sameValue");
  trace(ctx,"$DONE");
  return result => {
    assert.equal(Object.getPrototypeOf(result),promiseProto,path);
    const [C,c] = read(ctx,"[C,c]");
    assert.equal(Object.getPrototypeOf(C.prototype),proto,path);
    assert.equal(Object.getPrototypeOf(c),C.prototype,path);
    for (const obj of [c,C,C.prototype]) {
      assert.equal(Object.hasOwn(obj,"#m"),false,path);
      assert.equal(Reflect.has(obj,"#m"),false,path);
    }
    let i = 0;
    function same(expected,message = true) {
      const { k,args } = log[i++];
      assert.equal(k,"sameValue",path);
      assert.equal(args.length,message ? 3 : 2,path);
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      if (message) assert.equal(typeof args[2],"string",path);
      if (typeof message === "string") assert.equal(args[2],message,path);
    }
    if (method) {
      const [other,last] = read(ctx,"[other,ctorPromise]");
      assert.notEqual(other,c,path);
      assert.equal(Object.getPrototypeOf(other),C.prototype,path);
      assert.equal(Object.getPrototypeOf(last),promiseProto,path);
      assert.notEqual(last,result,path);
      const desc = Object.getOwnPropertyDescriptor(C.prototype,"ref");
      assert.equal(desc.enumerable,false,path);
      assert.equal(desc.configurable,true,path);
      assert.equal(desc.set,undefined,path);
      const f = Reflect.apply(desc.get,c,[]);
      assert.equal(typeof f,"function",path);
      assert.equal(Object.getPrototypeOf(f),gen ? genProto : asyncProto,path);
      assert.equal(f,Reflect.apply(desc.get,other,[]),path);
      assert.equal(f.name,"#m",path);
      // Negative readback on an unbranded receiver with the same prototype.
      assert.throws(() => Reflect.apply(desc.get,Object.create(C.prototype),[]),
        e => Object.getPrototypeOf(e) === typeError.prototype,path);
      for (let pass=0;pass<2;pass++) {
        same(false);
        same(false);
        same("function",false);
        same(f);
        same(f);
        same("#m");
      }
      for (let pass=0;pass<3;pass++) {
        same(false);
        same(false);
      }
      same(f);
      same("#m");
      for (let pass=0;pass<3;pass++) {
        const inside = pass < 2;
        if (gen) {
          const suffix = inside ? ", inside ctor" : "";
          same(42,"return from generator method" + suffix);
          same(true,"iterator is done" + suffix);
        } else {
          same(42,inside ? "already defined in the ctor" : "function return");
        }
      }
    } else {
      assert.equal(Object.hasOwn(c,"method"),false,path);
      const d = Object.getOwnPropertyDescriptor(C.prototype,"method");
      assert.equal(typeof d.value,"function",path);
      assert.equal(d.enumerable,false,path);
      assert.equal(d.writable,true,path);
      assert.equal(d.configurable,true,path);
      same("test262",false);
    }
    assert.equal(i,spec.probes,path);
    assert.equal(log.length,i+1,path);
    assert.equal(log[i].k,"$DONE",path);
    assert.equal(log[i].args.length,1,path);
    assert.equal(log[i].args[0],undefined,path);
  };
}
