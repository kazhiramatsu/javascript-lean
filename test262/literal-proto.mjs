import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/expressions/object/11.1.5_3-3-1.js",{"sha256":"b00c0573048302054bd77ccc5d834a29f0f90c26fcc189b7d8b5f55327e04fdf","profile":"literalProto","kind":"readonly","probes":2}],
  ["test/language/expressions/object/11.1.5_4-5-1.js",{"sha256":"533c7a1269582aa1e138df9f0b6773cd30745a8c26d1de7f84ca7867ecf0756c","profile":"literalProto","kind":"readonlySecond","probes":1}],
  ["test/language/expressions/object/__proto__-permitted-dup.js",{"sha256":"22d27f287beaf1fa64a9700f591be84c6c3d0af1a200f2d948abc6c7b06c9d94","profile":"literalProto","kind":"ordinary","probes":2}],
  ["test/language/expressions/object/__proto__-poisoned-object-prototype.js",{"sha256":"d40147e037d624da8dbb4c3e72fecfc3bd03238077f3613b00c3d12a475243af","profile":"literalProto","kind":"poison","probes":2}],
]);

function install(ctx,row,mode,spec) {
  const { path } = row;
  const probes = literalProbes(ctx,path);
  const [O,F] = new Script("[Object.prototype,Function.prototype]")
    .runInContext(ctx,{timeout:1000});
  const name = "__proto__";
  const old = Object.getOwnPropertyDescriptor(O,name);
  function names(obj,...list) {
    const keys = Reflect.ownKeys(obj);
    assert.equal(keys.length,list.length,path);
    for (let i=0;i<list.length;i++) assert.equal(keys[i],list[i],path);
  }
  function data(obj,k,v) { expectData(path,obj,k,v,true,true,true); }
  function fn(f,n,k) {
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),F,path);
    expectData(path,f,"name",n,false,false,true);
    expectData(path,f,"length",k,false,false,true);
  }
  return completion => {
    assert.equal(completion,undefined,path);
    switch (spec.kind) {
      case "readonly":
      case "readonlySecond": {
        const first = spec.kind === "readonly";
        const p = first ? "prop" : "prop2";
        assert.equal(Object.getPrototypeOf(ctx.obj),O,path);
        expectData(path,O,p,100,false,false,true);
        if (first) names(ctx.obj,p);
        else {
          names(ctx.obj,"prop1",p);
          data(ctx.obj,"prop1",101);
        }
        data(ctx.obj,p,12);
        probes.truth('obj.hasOwnProperty("'+p+'") !== true');
        if (first) probes.same(12,"obj.prop");
        break;
      }
      case "ordinary": {
        assert.equal(Object.getPrototypeOf(ctx.obj),null,path);
        const other = ["__proto_","__proto","_proto__","proto__"];
        names(ctx.obj,...other,name);
        for (const k of other) data(ctx.obj,k,null);
        const d = Object.getOwnPropertyDescriptor(ctx.obj,name);
        assert.equal(d.enumerable,true,path);
        assert.equal(d.configurable,true,path);
        fn(d.get,"get __proto__",0);
        fn(d.set,"set __proto__",1);
        assert.equal(Object.hasOwn(d.get,"prototype"),false,path);
        assert.equal(Object.hasOwn(d.set,"prototype"),false,path);
        assert.equal(Object.getPrototypeOf(ctx.desc),O,path);
        names(ctx.desc,"get","set","enumerable","configurable");
        for (const k of ["get","set","enumerable","configurable"]) data(ctx.desc,k,d[k]);
        probes.same(33);
        probes.same(44);
        break;
      }
      case "poison": {
        const d = Object.getOwnPropertyDescriptor(O,name);
        assert.equal(d.get,old.get,path);
        assert.notEqual(d.set,old.set,path);
        fn(d.set,"set",0);
        assert.equal(d.configurable,true,path);
        assert.equal(d.enumerable,false,path);
        assert.equal(Object.getPrototypeOf(ctx.proto),O,path);
        assert.equal(Object.getPrototypeOf(ctx.object),ctx.proto,path);
        names(ctx.proto);
        names(ctx.object);
        probes.truth();
        probes.same(ctx.proto);
        break;
      }
      default: assert.fail(path);
    }
    probes.finish(spec.probes);
  };
}

export const literalProto = makeObserver(cases,install);
