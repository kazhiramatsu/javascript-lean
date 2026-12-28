import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/expressions/object/accessor-name-computed-in.js",{"sha256":"1157ef239c9d5e1e6d609b351ef11b3576e147d769f1e295f83d1515b953d47e","profile":"literalKeys","kind":"has","probes":2}],
  ["test/language/expressions/object/accessor-name-computed-yield-expr.js",{"sha256":"ad92473c79c5ca89f4067768636bee4f309199025794768d4c30a0f5b5349a79","profile":"literalKeys","kind":"accessorResume","probes":2}],
  ["test/language/expressions/object/accessor-name-computed-yield-id.js",{"sha256":"1484af2127f4088eaace5f3cef7a806b666a85dd03a4dcbcaacbdf82e1da4573","profile":"literalKeysSloppy","kind":"accessorBinding","probes":2}],
  ["test/language/expressions/object/computed-property-evaluation-order.js",{"sha256":"6a3a8f6565243f33cf76d6611a554008ab3fb45205b93de3ef88d4081d1d0789","profile":"literalKeys","kind":"order","probes":7}],
  ["test/language/expressions/object/computed-property-name-topropertykey-before-value-evaluation.js",{"sha256":"ecc23f97a09a3bbb1646887fa4ed90aac2c0cacb25525e55ded833b5ace2c375","profile":"literalKeys","kind":"convert","probes":1}],
  ["test/language/expressions/object/method-definition/computed-property-name-yield-expression.js",{"sha256":"a20f4535edf268b7231cd95349e0f244655566c44781b29b494a295f9a5cb3be","profile":"literalKeysSloppy","kind":"yielding","probes":4}],
  ["test/language/expressions/object/method-definition/generator-prop-name-eval-error.js",{"sha256":"61c8f38de7c01741891ce03dad9d88eaabb0f9552155757b8ccfb012c2136922","profile":"literalKeys","kind":"generatorError","probes":1}],
  ["test/language/expressions/object/method-definition/generator-prop-name-yield-expr.js",{"sha256":"d9230aa14d6d8a5bf0a8dbd2ce6d1f39bec7fcdf3ccfd0deb7f9d0d61342f0cb","profile":"literalKeysSloppy","kind":"generatorResume","probes":3}],
  ["test/language/expressions/object/method-definition/generator-prop-name-yield-id.js",{"sha256":"7fdffe88e29a030a218ceff246787dca1ad9666048638cd21bf080946a0178dd","profile":"literalKeysSloppy","kind":"generatorBinding","probes":1}],
  ["test/language/expressions/object/method-definition/name-prop-name-eval-error.js",{"sha256":"02998a67b0039fb020852d351a25deb732213f517208155428e355aad016af3e","profile":"literalKeys","kind":"ordinaryError","probes":1}],
  ["test/language/expressions/object/method-definition/name-prop-name-yield-expr.js",{"sha256":"42743ba324bc5924f6d77adb28e712426990ee9384509dac34b5543e2f9e6449","profile":"literalKeysSloppy","kind":"ordinaryResume","probes":3}],
  ["test/language/expressions/object/method-definition/name-prop-name-yield-id.js",{"sha256":"d8de002d2b9f4c1f1a6cbdd35a85b13307bddc6a16d87b1c979c09bd3144d97b","profile":"literalKeysSloppy","kind":"ordinaryBinding","probes":1}],
]);

function install(ctx,row,mode,spec) {
  const { path } = row;
  const probes = literalProbes(ctx,path);
  const [O,F,G,E] = new Script(
    "[Object.prototype,Function.prototype,Object.getPrototypeOf(function*(){}),Test262Error]"
  ).runInContext(ctx,{timeout:1000});
  function keys(obj,...want) {
    assert.equal(Object.getPrototypeOf(obj),O,path);
    const list = Reflect.ownKeys(obj);
    assert.equal(list.length,want.length,path);
    for (let j=0;j<want.length;j++) assert.equal(list[j],want[j],path);
  }
  function method(f,name,arity=0,proto=F) {
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),proto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",arity,false,false,true);
    assert.equal(Object.hasOwn(f,"prototype"),proto===G,path);
    if (proto===G) assert.equal(Object.getPrototypeOf(f.prototype),G.prototype,path);
  }
  function accessor(s,get,set) {
    const d = Object.getOwnPropertyDescriptor(ctx.obj,s);
    assert.equal(d.enumerable,true,path);
    assert.equal(d.configurable,true,path);
    assert.equal(Object.hasOwn(d,"get"),true,path);
    assert.equal(Object.hasOwn(d,"set"),true,path);
    if (get) method(d.get,"get "+s);
    else assert.equal(d.get,undefined,path);
    if (set) method(d.set,"set "+s,1);
    else assert.equal(d.set,undefined,path);
  }
  function data(obj,k,v) { expectData(path,obj,k,v,true,true,true); }
  return completion => {
    assert.equal(completion,undefined,path);
    const kind = spec.kind;
    switch (kind) {
      case "has":
        assert.equal(Object.getPrototypeOf(ctx.empty),null,path);
        assert.equal(Reflect.ownKeys(ctx.empty).length,0,path);
        keys(ctx.obj,"false");
        accessor("false",false,true);
        assert.equal(ctx.value,"via set",path);
        probes.same("via get");
        probes.same("via set");
        break;
      case "accessorResume":
      case "accessorBinding":
        if (kind==="accessorResume") {
          keys(ctx.obj,"first","second");
          accessor("first",true,false);
          accessor("second",false,true);
        } else {
          assert.equal(ctx.yield,"y",path);
          keys(ctx.obj,"y");
          accessor("y",true,true);
        }
        assert.equal(ctx.yieldSet,"set yield",path);
        probes.same("get yield");
        probes.same("set yield");
        break;
      case "order":
        assert.equal(ctx.counter,6,path);
        keys(ctx.o,"1","3","5");
        assert.equal(Array.isArray(ctx.keys),true,path);
        assert.equal(ctx.keys.length,3,path);
        probes.same(3,"3 PropertyDefinitions should result in 3 properties");
        for (let j=0;j<3;j++) {
          const k = String(j*2+1);
          assert.equal(ctx.keys[j],k,path);
          data(ctx.o,k,j*2+2);
          probes.same(k);
          probes.same(j*2+2);
        }
        break;
      case "convert":
        keys(ctx.key,"toString");
        method(ctx.key.toString,"toString");
        data(ctx.key,"toString",ctx.key.toString);
        assert.equal(ctx.value,"ok",path);
        keys(ctx.obj,"p");
        data(ctx.obj,"p","ok");
        probes.same("ok");
        break;
      case "yielding": {
        const obj = new Script("outcome").runInContext(ctx,{timeout:1000});
        keys(obj,"undefined","a");
        data(obj,"undefined",1);
        data(obj,"a","a");
        probes.same(10);
        probes.same(20);
        probes.same(1);
        probes.same("a");
        break;
      }
      case "ordinaryError":
      case "generatorError":
        probes.throws(E);
        break;
      case "ordinaryResume":
      case "generatorResume":
      case "ordinaryBinding":
      case "generatorBinding": {
        const resume = kind.endsWith("Resume");
        const name = resume ? "propNameViaExpression" : "propName";
        const proto = kind.startsWith("generator") ? G : F;
        keys(ctx.obj,name);
        data(ctx.obj,name,ctx.obj[name]);
        method(ctx.obj[name],name,0,proto);
        assert.equal(ctx.yield,resume ? "propNameViaIdentifier" : name,path);
        if (resume) {
          probes.same(null);
          probes.truth("The property name is not taken from the 'yield' variable");
          probes.truth("The property name is taken from the yield expression");
        } else probes.truth("The property name is taken from the 'yield' variable");
        break;
      }
      default: assert.fail(path);
    }
    probes.finish(spec.probes);
  };
}

function profile(name) {
  return makeObserver(new Map([...cases].filter(([,entry]) => entry.profile === name)),install);
}
export const literalKeys = profile("literalKeys");
export const literalKeysSloppy = profile("literalKeysSloppy");
