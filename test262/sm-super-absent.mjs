import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropBasicChain.js",{"sha256":"685ab58105fdc9c413c5df5ffee799496139d4766b159dfca589a9c153f36d2c","kind":"chain","probes":1,"profile":"smSuperAbsent"}],
  ["test/staging/sm/class/superPropDVG.js",{"sha256":"8024ff2a5dd5f5aa27711a1838c5987849d32deee688de57afe7adcaf487201a","kind":"calls","probes":3,"profile":"smSuperAbsent"}],
  ["test/staging/sm/class/superPropLazyInnerFunction.js",{"sha256":"6807723273ec137b6bd2ccd32f8d3f9dde1301910098f0f9c2fd474a29d170c5","kind":"getter","probes":1,"profile":"smSuperAbsent"}],
]);

// The user catch is silent. After the unchanged run, recheck in a
// separate realm whose inherited getter still supplies undefined.
function localCatch(source,path,mode,originalRoot) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const root = ctx.Object.prototype;
  assert.notEqual(root,originalRoot,path);
  assert.equal(Object.hasOwn(root,"actual"),false,path);
  const seen = [];
  Object.defineProperty(root,"actual",{
    configurable:true,
    get(){ seen.push(this); return undefined; }
  });
  try {
    const code = mode === "strict" ? '"use strict";\n' + source : source;
    const result = new Script(code,{filename:path}).runInContext(ctx,{timeout:1000});
    assert.equal(result,undefined,path);
    assert.equal(seen.length,1,path);
    assert.equal(Object.getPrototypeOf(seen[0]),root,path);
    const d = Object.getOwnPropertyDescriptor(seen[0],"try");
    assert.equal(d.get.name,"get try",path);
    assert.equal(d.get.length,0,path);
    assert.equal(d.set,undefined,path);
    assert.equal(d.configurable && d.enumerable,true,path);
    assert.deepEqual(Reflect.ownKeys(seen[0]),["try"],path);
  } finally {
    assert.ok(Reflect.deleteProperty(root,"actual"),path);
  }
}

export const smSuperAbsent = makeObserver(cases,(ctx,{path},mode,spec,source) => {
  const root = ctx.Object.prototype;
  const field = {chain:"foo",calls:"prop",getter:"actual"}[spec.kind];
  assert.equal(field in root,false,path);
  const expected = spec.kind === "getter" ? [] : Array(spec.probes).fill(ctx.TypeError);
  const catches = observeClassThrows(ctx,path,expected,fn => {
    assert.equal(Object.getPrototypeOf(fn),ctx.Function.prototype,path);
    assert.equal(fn.length,0,path);
    assert.equal(Object.hasOwn(fn,"prototype"),false,path);
    if (spec.kind === "chain") assert.equal(fn,ctx.o.access,path);
  });
  return result => {
    catches();
    assert.equal(result,undefined,path);
    assert.equal(field in root,false,path);
    if (spec.kind === "getter") {
      assert.equal(ctx.testcase.name,"testcase",path);
      assert.equal(ctx.testcase.length,0,path);
      assert.equal(Object.hasOwn(ctx,"tokenCodes"),false,path);
      localCatch(source,path,mode,root);
    } else if (spec.kind === "chain") {
      assert.equal(Object.getPrototypeOf(ctx.o),root,path);
      assert.equal(ctx.o.access.name,"access",path);
    } else {
      assert.notEqual(ctx.ol,ctx.olElem,path);
      assert.equal(Object.hasOwn(ctx,"prop"),false,path);
      for (const object of [ctx.ol,ctx.olElem]) {
        assert.equal(Object.getPrototypeOf(object),root,path);
        assert.equal(object.testNonExistent.name,"testNonExistent",path);
        assert.equal(Object.hasOwn(object.testNonExistent,"prototype"),false,path);
      }
      const C = new Script("testNonExistent").runInContext(ctx,{timeout:1000});
      assert.equal(Object.getPrototypeOf(C.prototype),root,path);
    }
  };
});
