import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/expressions/object/ident-name-prop-name-literal-await-static-init.js",{"sha256":"4d2e9593d6ab326c4297bd14f0c52e7c3ecb6bc31d4cd7d30cdab636e1288a79","profile":"literalMethod","kind":"label","probes":0}],
  ["test/language/expressions/object/identifier-shorthand-await-strict-mode.js",{"sha256":"9a2c989938bcf424e5deed711b6f58f990168a2fe5dfc760732d7825681dfbde","profile":"literalMethodSloppy","kind":"ordinary","probes":0}],
  ["test/language/expressions/object/identifier-shorthand-static-init-await-valid.js",{"sha256":"61a51210d66c0afb957bc04c3bdc202242a2a824552105a61f958534f78f5901","profile":"literalMethod","kind":"arrow","probes":0}],
  ["test/language/expressions/object/let-non-strict-access.js",{"sha256":"8048604dd33950ae9156fc5a12149de7d9f6ec0755df28a8cd21527f060f78a8","profile":"literalMethodSloppy","kind":"let","probes":1}],
  ["test/language/expressions/object/let-non-strict-syntax.js",{"sha256":"bd4f1e1ea5ff194da98a3b96764b97221374cf2adc8f28fe8cf1b0245e66377f","profile":"literalMethodSloppy","kind":"let","probes":0}],
  ["test/language/expressions/object/method-definition/generator-invoke-fn-no-strict.js",{"sha256":"9a8fb3650fc418870f75b665bc1fa58a3d08ec368b4f552f8aba47965bae86a7","profile":"literalMethodSloppy","kind":"generatorGlobal","probes":1}],
  ["test/language/expressions/object/method-definition/generator-invoke-fn-strict.js",{"sha256":"2538de7b4d0db70bc90f26318b2efc018a0900f299ec0def5d54ffd44ba9c12d","profile":"literalMethodSloppy","kind":"generatorStrict","probes":1}],
  ["test/language/expressions/object/method-definition/generator-params.js",{"sha256":"0dc27257bc66985c031a425ce2156066cb4bdad95aaeba2429100e39953b371c","profile":"literalMethod","kind":"generatorParams","probes":3}],
  ["test/language/expressions/object/method-definition/name-invoke-ctor.js",{"sha256":"368867612a27ccf6e58c9c378d8d1fa1fc66dd721442cbefeee19c1f3c4d406c","profile":"literalMethod","kind":"construct","probes":1}],
  ["test/language/expressions/object/method-definition/name-invoke-fn-no-strict.js",{"sha256":"c553cfc1db967a9e3826548b739eaa7c5c591d8f3fe31b639a334e108c53fb49","profile":"literalMethodSloppy","kind":"global","probes":1}],
  ["test/language/expressions/object/method-definition/name-invoke-fn-strict.js",{"sha256":"434d602de86258e499dbb1736c70714143ac0a578d1ea502435c3c726194935c","profile":"literalMethodSloppy","kind":"strict","probes":1}],
  ["test/language/expressions/object/method-definition/name-param-id-yield.js",{"sha256":"4e4a4519a11f80c069c6cbd07bcd1df70d202670ed2cd50fadc3885dac1d512a","profile":"literalMethodSloppy","kind":"param","probes":1}],
  ["test/language/expressions/object/method-definition/name-param-init-yield.js",{"sha256":"bff62966bed5c0d54cd4a38f220a40c94eb652d2ebb85027bd6df22180cc9076","profile":"literalMethodSloppy","kind":"default","probes":1}],
  ["test/language/expressions/object/method-definition/name-params.js",{"sha256":"384969b5895c1bd54cb1fcd45b9d64ea1664c2fb959bf50e2fddd504b2c92461","profile":"literalMethod","kind":"params","probes":3}],
  ["test/language/expressions/object/method-definition/object-method-returns-promise.js",{"sha256":"b662288ac3b055d0c77c6887eca42c8b1ce012c171c71481a534c3bd9c0c477a","profile":"literalMethod","kind":"promise","probes":1}],
  ["test/language/expressions/object/method-definition/static-init-await-binding-accessor.js",{"sha256":"d0145e61991e4c9ab31097acfdeb36ef9f325bf0d4c856f436f3e3fedf73f9ef","profile":"literalMethod","kind":"bindingSet","probes":0}],
  ["test/language/expressions/object/method-definition/static-init-await-binding-generator.js",{"sha256":"2e90d87f43920f37e8f80889e7fed9b39661ce0d0220708eeba054cd916c903f","profile":"literalMethod","kind":"bindingGen","probes":0}],
  ["test/language/expressions/object/method-definition/static-init-await-binding-normal.js",{"sha256":"ffa85aa77041bc851d1843721a432d300111ac4106adeb049bdfad0c4e006ca2","profile":"literalMethod","kind":"binding","probes":0}],
  ["test/language/expressions/object/method-definition/static-init-await-reference-accessor.js",{"sha256":"798e2de84c941240d8dd76773e96e7aaa8273e3f0e609156bef684c0c2dfe83d","profile":"literalMethod","kind":"refSet","probes":2}],
  ["test/language/expressions/object/method-definition/static-init-await-reference-generator.js",{"sha256":"cd2677c40d054fcbf8ef2e9efa8de76f3e43826849edb4303b346edef7d1adc8","profile":"literalMethod","kind":"refGen","probes":2}],
  ["test/language/expressions/object/method-definition/static-init-await-reference-normal.js",{"sha256":"0fc50b8e1853006f7f9c203697f0d7baedb194b54868328670111965e2cc34c6","profile":"literalMethod","kind":"ref","probes":2}],
  ["test/language/expressions/object/properties-names-eval-arguments.js",{"sha256":"bee63375f1a2fbcf902ba1de96822741a94feabf8c04aafa5777dc2cec97472c","profile":"literalMethod","kind":"special","probes":2}],
  ["test/language/expressions/object/property-name-yield.js",{"sha256":"930ada0c729b65875b13e68d9c2719fbfe37bbdc5bc4dd0e68726c2237c4d1f2","profile":"literalMethod","kind":"yieldLabel","probes":0}],
  ["test/language/expressions/object/yield-non-strict-access.js",{"sha256":"b3cd9a45bf610907cb8f1c8c2cd27882bc7dc3ac75e7084baf8f21ecfe335175","profile":"literalMethodSloppy","kind":"yield","probes":1}],
  ["test/language/expressions/object/yield-non-strict-syntax.js",{"sha256":"e61e69829fd093d715141cc6b5da1d6a72794489adbd2b5101e32e4e42ed1ea1","profile":"literalMethodSloppy","kind":"yield","probes":0}],
]);

function install(ctx,row,mode,spec) {
  const { path } = row;
  const probes = literalProbes(ctx,path);
  const global = ctx.globalThis;
  const [O,F,G,A,P,T] = new Script(
    "[Object.prototype,Function.prototype,Object.getPrototypeOf(function*(){}),"+
    "Object.getPrototypeOf(async function(){}),Promise.prototype,TypeError]"
  ).runInContext(ctx,{timeout:1000});

  function metadata(f,name,n,proto) {
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),proto,path);
    expectData(path,f,"name",name,false,false,true);
    expectData(path,f,"length",n,false,false,true);
  }
  function method(f,n,proto = F,name = "method") {
    metadata(f,name,n,proto);
    assert.equal(Object.hasOwn(f,"prototype"),proto === G,path);
    if (proto === G) assert.equal(Object.getPrototypeOf(f.prototype),G.prototype,path);
  }
  function property(o,k,v) { expectData(path,o,k,v,true,true,true); }
  function visible(object,n,proto = F,name = "method") {
    assert.equal(Object.getPrototypeOf(object),O,path);
    property(object,name,object[name]);
    method(object[name],n,proto,name);
  }
  function staticClass() {
    const C = new Script("C").runInContext(ctx,{timeout:1000});
    assert.equal(Object.hasOwn(ctx,"C"),false,path);
    metadata(C,"C",0,F);
    expectData(path,C,"prototype",C.prototype,false,false,false);
    expectData(path,C.prototype,"constructor",C,true,false,true);
    assert.equal(Object.getPrototypeOf(C.prototype),O,path);
  }

  return outcome => {
    const k = spec.kind;
    const empty = ["binding","bindingGen","bindingSet","label","arrow"].includes(k);
    if (k !== "yieldLabel" && k !== "ordinary") {
      assert.equal(outcome,empty && mode === "strict" ? "use strict" : undefined,path);
    }
    switch (k) {
      case "label": case "arrow":
      case "binding": case "bindingGen": case "bindingSet":
        assert.equal(Object.hasOwn(ctx,"await"),false,path);
        staticClass();
        break;
      case "ref": case "refSet": case "refGen":
        staticClass();
        assert.equal(ctx.await,0,path);
        assert.equal(ctx.fromParam,0,path);
        assert.equal(ctx.fromBody,0,path);
        probes.same(0,"from parameter");
        probes.same(0,"from body");
        break;
      case "ordinary":
        metadata(outcome,"",0,F);
        expectData(path,outcome.prototype,"constructor",outcome,true,false,true);
        assert.equal(ctx.await,1,path);
        break;
      case "yieldLabel":
        assert.equal(Object.getPrototypeOf(outcome),O,path);
        property(outcome,"yield",1);
        break;
      case "yield": case "let":
        assert.equal(ctx[k],1,path);
        assert.equal(Object.getPrototypeOf(ctx.object),O,path);
        property(ctx.object,k,1);
        if (spec.probes) probes.same(1,"The value of `object."+k+"` is `1`");
        break;
      case "special":
        visible(ctx.o,0,F,"eval");
        visible(ctx.o,0,F,"arguments");
        probes.same(1,"`o.eval()` returns `1`");
        probes.same(2,"`o.arguments()` returns `2`");
        break;
      case "construct":
        visible(ctx.obj,0);
        probes.throws(T);
        break;
      case "promise":
        visible(ctx.obj,0,A);
        assert.equal(Object.getPrototypeOf(ctx.p),P,path);
        probes.truth("async functions return promise instances");
        break;
      case "generatorParams": case "params":
        visible(ctx.obj,3,k === "generatorParams" ? G : F);
        assert.equal(new Set([ctx.value1,ctx.value2,ctx.value3]).size,3,path);
        for (const i of [1,2,3]) {
          const v = ctx["value"+i];
          assert.equal(Object.getPrototypeOf(v),O,path);
          assert.equal(ctx["arg"+i],v,path);
          probes.same(v);
        }
        break;
      case "generatorGlobal": case "generatorStrict": case "global": case "strict": {
        method(ctx.method,0,k.startsWith("generator") ? G : F);
        const detached = k === "global" || k === "generatorGlobal";
        if (detached) assert.equal(ctx.global,global,path);
        const expected = detached ? global : undefined;
        assert.equal(ctx.thisValue,expected,path);
        probes.same(expected);
        break;
      }
      case "param": case "default":
        visible(ctx.obj,k === "param" ? 1 : 0);
        if (k === "default") assert.equal(ctx.yield,"default",path);
        probes.same(k === "default" ? "default" : "arg");
        break;
      default: assert.fail(path);
    }
    probes.finish(spec.probes);
  };
}

function profile(name) {
  return makeObserver(new Map([...cases].filter(([,entry]) => entry.profile === name)),install);
}

export const literalMethod = profile("literalMethod");
export const literalMethodSloppy = profile("literalMethodSloppy");
