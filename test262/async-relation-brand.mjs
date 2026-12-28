import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const path = "test/language/expressions/in/private-field-rhs-await-present.js";
const sha256 = "971666397af50d0e7618ad793a85a9e6bae6cd3ad7766ee3372adf306d4b91db";

export function relationBrandMetadata(row,profile,source) {
  if (profile !== "asyncRelationBrand") return null;
  assert.equal(row.path,path);
  assert.equal(row.sha256,sha256,path);
  assert.equal(createHash("sha256").update(source).digest("hex"),sha256,path);
  assert.deepEqual(row.flags,["async"],path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.includes,[],path);
  return { probes: 2 };
}

function read(ctx,code) {
  return new Script(code,{filename:"async-relation-brand-readback.js"})
    .runInContext(ctx,{timeout:1000});
}

export function monitorRelationBrand(ctx,label) {
  const [proto,asyncProto,promiseProto] = read(ctx,
    "[Object.prototype,Object.getPrototypeOf(async function(){}),Promise.prototype]");
  const events = [];
  function trace(obj,key) {
    obj[key] = new Proxy(obj[key],{
      apply(fn,self,args) {
        events.push({ key, args: [...args] });
        return Reflect.apply(fn,self,args);
      }
    });
  }
  trace(ctx.assert,"sameValue");
  trace(ctx,"$DONE");
  return result => {
    assert.equal(Object.getPrototypeOf(result),promiseProto,label);
    const C = read(ctx,"C");
    assert.equal(Object.getPrototypeOf(C.prototype),proto,label);
    const method = Object.getOwnPropertyDescriptor(C,"isNameIn");
    assert.equal(Object.getPrototypeOf(method.value),asyncProto,label);
    assert.equal(method.value.length,1,label);
    assert.equal(method.value.name,"isNameIn",label);
    assert.equal(method.enumerable,false,label);
    assert.equal(method.configurable,true,label);
    assert.equal(method.writable,true,label);
    assert.equal(Reflect.has(C.prototype,"then"),false,label);
    assert.equal(Reflect.has(C.prototype,"#field"),false,label);
    assert.equal(events.length,3,label);
    for (const [i,expected] of [true,false].entries()) {
      assert.equal(events[i].key,"sameValue",label);
      assert.equal(events[i].args.length,2,label);
      assert.equal(events[i].args[0],expected,label);
      assert.equal(events[i].args[1],expected,label);
    }
    assert.equal(events[2].key,"$DONE",label);
    assert.equal(events[2].args.length,1,label);
    assert.equal(events[2].args[0],undefined,label);
  };
}
