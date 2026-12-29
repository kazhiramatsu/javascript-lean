import assert from "node:assert/strict";
import {types} from "node:util";
import vm from "node:vm";

const cases = new Map([
  ["test/built-ins/Proxy/preventExtensions/trap-is-undefined-target-is-proxy.js",
    ["proxy",["Proxy","Reflect"]]],
  ["test/language/expressions/class/elements/class-name-static-initializer-default-export.js",
    ["default",["class-static-fields-public"]]],
  ["test/language/module-code/privatename-valid-no-earlyerr.js",
    ["private",["class","class-fields-private"]]],
]);

export const objectModuleProfile = path => cases.has(path) ? "moduleObject" : undefined;

export function objectMetadata(row) {
  const {path} = row;
  assert.ok(cases.has(path), path);
  const [kind,features] = cases.get(path);
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,features,["module"],["module"],[],["assert.js","sta.js"]], path);
  return kind;
}

export function objectAssertions(ctx, test) {
  const {path,objectCase} = test;
  const seen = [];
  const prevent = [];
  if (objectCase === "proxy") {
    const reflect = vm.runInContext("Reflect",ctx);
    reflect.preventExtensions = new Proxy(reflect.preventExtensions, {
      apply(target, receiver, args) {
        const result = Reflect.apply(target, receiver, args);
        prevent.push({object:args[0],result});
        return result;
      },
    });
    ctx.assert = new Proxy(ctx.assert, {
      apply(target, receiver, args) {
        seen.push(Array.from(args));
        return Reflect.apply(target, receiver, args);
      },
    });
  } else {
    ctx.assert.sameValue = new Proxy(ctx.assert.sameValue, {
      apply(target, receiver, args) {
        seen.push(Array.from(args));
        return Reflect.apply(target, receiver, args);
      },
    });
  }
  return () => {
    if (objectCase === "proxy") {
      assert.deepEqual(seen, [[true]], path);
      assert.equal(prevent.length, 1, path);
      assert.ok(types.isProxy(prevent[0].object), path);
      assert.equal(prevent[0].result, true, path);
      assert.equal(Reflect.isExtensible(prevent[0].object), false, path);
    } else {
      const expected = objectCase === "default" ? "default" : 42;
      assert.deepEqual(seen, [[expected,expected]], path);
    }
    for (const k of ["ns","nsTarget","nsProxy","className","innerclass","outer","test"]) {
      assert.ok(!(k in ctx), path);
    }
  };
}

export function objectResults(test, entry, requests, opened, modules) {
  const {path,objectCase} = test;
  assert.deepEqual(requests, [], path);
  assert.equal(opened.size, 0, path);
  assert.equal(modules.size, 1, path);
  assert.deepEqual(entry.moduleRequests.map(r => r.specifier),
    objectCase === "proxy" ? [entry.identifier] : [], path);
  assert.deepEqual(Object.keys(entry.namespace), objectCase === "default" ? ["default"] : [], path);
  assert.equal(Reflect.isExtensible(entry.namespace), false, path);
  if (objectCase === "default") {
    const ctor = entry.namespace.default;
    assert.equal(typeof ctor, "function", path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(ctor,"name"),
      {value:"default",writable:false,enumerable:false,configurable:true},path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(ctor,"f"),
      {value:"default",writable:true,enumerable:true,configurable:true},path);
  }
}
