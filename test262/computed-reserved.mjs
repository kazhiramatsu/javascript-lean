import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver,noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/computed-property-names/class/method/constructor-can-be-generator.js",{sha256:"65437264686a84ab1f0cc66e2d98bc1732bad9e284e3018977d8eb7beaa3b0d3",profile:"computedReserved",kind:"generator",probes:0}],
  ["test/language/computed-property-names/class/method/constructor-can-be-getter.js",{sha256:"31f4653990e40b0883f3582307b8389fdb901092c5c0cddcacc3db6ff04554ab",profile:"computedReserved",kind:"getter",probes:0}],
  ["test/language/computed-property-names/class/method/constructor-can-be-setter.js",{sha256:"5b567dda40c6917dee72c144628c29908626296430b9b4df804c72353a8803fd",profile:"computedReserved",kind:"setter",probes:0}],
  ["test/language/computed-property-names/class/method/constructor-duplicate-1.js",{sha256:"5fd09351ee095a31406e709370d59175f2ce9fa4a77ff0bf2b60c19ce2c5667f",profile:"computedReserved",kind:"explicitFirst",probes:0}],
  ["test/language/computed-property-names/class/method/constructor-duplicate-2.js",{sha256:"b6e69c0cd1cb25d18dca30542863c5688a1f54319a5748ca70c061dc703db17f",profile:"computedReserved",kind:"explicitLast",probes:0}],
  ["test/language/computed-property-names/class/method/constructor-duplicate-3.js",{sha256:"e2597401a13ab93821f22a3a4d02af0917176440834bba5340b984bbd683b4e1",profile:"computedReserved",kind:"duplicates",probes:0}],
  ["test/language/computed-property-names/class/method/constructor.js",{sha256:"4e3f25aa76f5da16f6ff8fdb8522a30ef38f805cae450b5462e0407635f07f4c",profile:"computedReserved",kind:"invoked",probes:2}],
  ["test/language/computed-property-names/class/static/generator-constructor.js",{sha256:"4afe9b2b40358d96c3cc022de8188204868eac50cc683d374cf147a181682073",profile:"computedReserved",kind:"staticGenerator",probes:0}],
  ["test/language/computed-property-names/class/static/generator-prototype.js",{sha256:"ded253b13a7ca38adc64e0653dcc69285f2d64100a5ca1dc3ac87dc1d7a50f17",profile:"computedReserved",kind:"throwsGenerator",probes:1}],
  ["test/language/computed-property-names/class/static/getter-constructor.js",{sha256:"3884fb1a342b7b1ade92e231c114e97a8659c328b901a787d34275abd5b03d1e",profile:"computedReserved",kind:"staticGetter",probes:0}],
  ["test/language/computed-property-names/class/static/getter-prototype.js",{sha256:"3144e82ba505d2dabf21fe66d43e3bbee49eb551bd84aa8821f9ec45b1648be6",profile:"computedReserved",kind:"throwsGetter",probes:1}],
  ["test/language/computed-property-names/class/static/method-constructor.js",{sha256:"84bf3faaaeb9096fca02980c6a9c310097a0397ed17e9338fd7dc94f303a1e1c",profile:"computedReserved",kind:"staticMethod",probes:0}],
  ["test/language/computed-property-names/class/static/method-prototype.js",{sha256:"5797d716cd39591d66c27f6c2f11d018068ca89d6e0ebe37121cd1cf711ccb0c",profile:"computedReserved",kind:"throwsMethod",probes:1}],
  ["test/language/computed-property-names/class/static/setter-constructor.js",{sha256:"4b0564beca6cbe854553121dc1bdbb64c69799262770892f73a38f16ca60979e",profile:"computedReserved",kind:"staticSetter",probes:0}],
  ["test/language/computed-property-names/class/static/setter-prototype.js",{sha256:"7ff510a161f2c366f41276c8165b8e01dba0e6eb860272f16f5c34d276b23d5f",profile:"computedReserved",kind:"throwsSetter",probes:1}],
]);

function install(ctx,row,mode,{kind,probes}) {
  const {path} = row;
  const clean = noFailure(ctx,path);
  const fnProto = ctx.Function.prototype;
  const objProto = ctx.Object.prototype;
  const genProto = new Script("Object.getPrototypeOf(function*(){})").runInContext(ctx,{timeout:1000});
  const denied = kind.startsWith("throws");
  const called = kind === "invoked";
  const error = ctx.TypeError;
  const events = [];
  let rejected = 0;
  ctx.assert = new Proxy(ctx.assert,{
    apply(fn,self,args) {
      events.push("assert");
      assert.equal(args.length,2,path);
      assert.equal(args[0],true,path);
      assert.equal(typeof args[1],"string",path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      events.push("sameValue");
      assert.equal(args.length,3,path);
      assert.equal(args[0],1,path);
      assert.equal(args[1],1,path);
      assert.equal(typeof args[2],"string",path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      events.push("throws");
      assert.equal(args.length,2,path);
      assert.equal(args[0],error,path);
      assert.equal(typeof args[1],"function",path);
      const body = new Proxy(args[1],{
        apply(call,receiver,values) {
          assert.equal(values.length,0,path);
          try {
            return Reflect.apply(call,receiver,values);
          } catch (e) {
            assert.equal(Object.getPrototypeOf(e),error.prototype,path);
            assert.equal(e.constructor,error,path);
            rejected++;
            throw e;
          }
        }
      });
      const result = Reflect.apply(fn,self,[error,body]);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return result => {
    clean();
    assert.equal(events.length,probes,path);
    assert.equal(rejected,denied ? 1 : 0,path);
    assert.equal(result,!denied && !called && mode === "strict" ? "use strict" : undefined,path);
    if (denied) {
      assert.equal(events[0],"throws",path);
      assert.equal(new Script("typeof C").runInContext(ctx,{timeout:1000}),"undefined",path);
      return;
    }
    if (called) {
      assert.equal(events[0],"assert",path);
      assert.equal(events[1],"sameValue",path);
    }
    const name = ["getter","setter","generator"].includes(kind) ? "C4" : "C";
    const cls = new Script(name).runInContext(ctx,{timeout:1000});
    assert.equal(Object.getPrototypeOf(cls),fnProto,path);
    assert.equal(Object.getPrototypeOf(cls.prototype),objProto,path);
    expectData(path,cls,"name",name,false,false,true);
    expectData(path,cls,"length",0,false,false,true);
    expectData(path,cls,"prototype",cls.prototype,false,false,false);
    const statics = kind.startsWith("static");
    if (statics) expectData(path,cls.prototype,"constructor",cls,true,false,true);
    else assert.equal(Object.hasOwn(cls,"constructor"),false,path);
    const obj = statics ? cls : cls.prototype;
    const d = Object.getOwnPropertyDescriptor(obj,"constructor");
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,true,path);
    const getter = kind.toLowerCase().endsWith("getter");
    const setter = kind.toLowerCase().endsWith("setter");
    const generator = kind.toLowerCase().endsWith("generator");
    if (getter || setter) {
      assert.equal("value" in d,false,path);
      assert.equal(getter ? d.set : d.get,undefined,path);
    } else {
      expectData(path,obj,"constructor",d.value,true,false,true);
    }
    const method = getter ? d.get : setter ? d.set : d.value;
    assert.equal(typeof method,"function",path);
    assert.notEqual(method,cls,path);
    assert.equal(Object.getPrototypeOf(method),generator ? genProto : fnProto,path);
    assert.equal(method.name,getter ? "get constructor" : setter ? "set constructor" : "constructor",path);
    assert.equal(method.length,setter ? 1 : 0,path);
  };
}

export const computedReserved = makeObserver(cases,install);
