import assert from "node:assert/strict";
import { Script } from "node:vm";
import { expectData } from "./annex-eval-common.mjs";
import { makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";

const cases = new Map([
  ["test/language/expressions/object/concise-generator.js",{"sha256":"a2959c12bc96d2bca623e7aa12b35287849175221666c57f0f8eaedf059a8ef7","profile":"literalSuper","kind":"yieldCall","probes":1}],
  ["test/language/expressions/object/getter-super-prop.js",{"sha256":"e29a607e9d98f85b4a4fe551af803f82c5ac953bb1dbf5c5f7b518da54508c4d","profile":"literalSuper","kind":"getter","probes":3}],
  ["test/language/expressions/object/method-definition/generator-super-prop-body.js",{"sha256":"a99d62a53ff2b7459674984b709ad45e228ca2cc02ba345a521fdf8488e716d7","profile":"literalSuper","kind":"generatorBody","probes":1}],
  ["test/language/expressions/object/method-definition/generator-super-prop-param.js",{"sha256":"d1f2016bb1e351174963df483a25ded2b7279245d087855dc286ed18d7109cb5","profile":"literalSuper","kind":"generatorParam","probes":1}],
  ["test/language/expressions/object/method-definition/name-super-prop-body.js",{"sha256":"f9d5f8eb21a42976141dfc8ddf1a41d1f07b5b4d0b7b92c7ac8af4d544a7c45c","profile":"literalSuper","kind":"methodBody","probes":1}],
  ["test/language/expressions/object/method-definition/name-super-prop-param.js",{"sha256":"490c6491daa1e66d66fffe5b0a6da45f88af025849ab75198f890e77d42383e1","profile":"literalSuper","kind":"methodParam","probes":1}],
  ["test/language/expressions/object/method.js",{"sha256":"d5b90200e8574970f460a0e8328b752def1abdf11d5146bbe69319a26f70424c","profile":"literalSuper","kind":"method","probes":3}],
  ["test/language/expressions/object/setter-super-prop.js",{"sha256":"bad720fb6fb8938d250de67f439dc64623ff166b7202ac4c6e4961cdfb880c50","profile":"literalSuper","kind":"setter","probes":3}],
]);

function install(ctx,row,mode,spec) {
  const { path } = row;
  const probes = literalProbes(ctx,path);
  const [O,F,G,stringMethod] = new Script(
    "[Object.prototype,Function.prototype,Object.getPrototypeOf(function*(){}),Object.prototype.toString]"
  ).runInContext(ctx,{timeout:1000});
  function method(o,name,arity,gen = false) {
    const f = o[name];
    expectData(path,o,name,f,true,true,true);
    assert.equal(Object.getPrototypeOf(f),gen ? G : F,path);
    assert.equal(f.name,name,path);
    assert.equal(f.length,arity,path);
    assert.equal(Object.hasOwn(f,"prototype"),gen,path);
    if (gen) assert.equal(Object.getPrototypeOf(f.prototype),G.prototype,path);
  }
  function accessor(o,set) {
    const d = Object.getOwnPropertyDescriptor(o,"x");
    const f = set ? d.set : d.get;
    assert.equal(set ? d.get : d.set,undefined,path);
    assert.equal(d.enumerable,true,path);
    assert.equal(d.configurable,true,path);
    assert.equal(Object.getPrototypeOf(f),F,path);
    assert.equal(f.length,set ? 1 : 0,path);
    assert.equal(f.name,set ? "set x" : "get x",path);
    return f;
  }
  return result => {
    assert.equal(result,undefined,path);
    const k = spec.kind;
    const changed = ", after executing `Object.setPrototypeOf(object, proto);`";
    if (k.endsWith("Param") || k.endsWith("Body")) {
      const g = k.startsWith("generator");
      const o = ctx.obj;
      assert.equal(Object.getPrototypeOf(o),O,path);
      expectData(path,o,"toString",null,true,true,true);
      assert.equal(O.toString,stringMethod,path);
      method(o,g ? "foo" : "method",0,g);
      probes.same(stringMethod);
    } else {
      const parent = ctx.proto, child = ctx.object;
      assert.equal(Object.getPrototypeOf(parent),O,path);
      assert.equal(Object.getPrototypeOf(child),parent,path);
      switch (k) {
        case "getter":
        case "setter": {
          const set = k === "setter";
          assert.notEqual(accessor(parent,set),accessor(child,set),path);
          expectData(path,parent,"_x",set ? 0 : 42,true,true,true);
          if (set) {
            expectData(path,child,"_x",1,true,true,true);
            probes.same(1,"`object.x = 1` is `1`"+changed);
          } else {
            assert.equal(Object.hasOwn(child,"_x"),false,path);
            probes.same("proto42","The value of `object.x` is `'proto42'`"+changed);
          }
          const x = set ? 1 : 42, y = set ? 0 : 42;
          probes.same(x,"The value of `object._x` is `"+x+"`"+changed);
          probes.same(y,"The value of `Object.getPrototypeOf(object)._x` is `"+y+"`");
          break;
        }
        case "yieldCall":
          method(parent,"method",0);
          method(child,"g",0,true);
          assert.equal(child.toString,stringMethod,path);
          assert.equal(Reflect.has(child,Symbol.toPrimitive),false,path);
          assert.equal(Reflect.has(child,Symbol.toStringTag),false,path);
          probes.same(42,"The value of `object.g().next().value` is `42`"+changed+
            ", where `object [object Object]`");
          break;
        case "method":
          method(parent,"method",1);
          method(child,"method",1);
          assert.notEqual(parent.method,child.method,path);
          probes.same("proto42","`object.method(42)` returns `'proto42'`"+changed);
          probes.same("proto42","`proto.method(42)` returns `'proto42'`"+changed);
          probes.same("proto42","`Object.getPrototypeOf(object).method(42)` returns `'proto42'`");
          break;
        default: assert.fail(path);
      }
    }
    probes.finish(spec.probes);
  };
}

export const literalSuper = makeObserver(cases,install);
