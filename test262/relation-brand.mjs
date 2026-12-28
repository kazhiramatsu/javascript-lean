import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/in/private-field-presence-accessor-shadowed.js",{sha256:"8b7b2f40e17f111b526f7b9ae6d52fe1850b305fb790afe0995a61451d80ecf8",profile:"relationBrand",kind:"nestedGetter",probes:4}],
  ["test/language/expressions/in/private-field-presence-accessor.js",{sha256:"51962445bc34dd33a3349fbd7d87009d50d1f60f6dd04a48b4fb1085080bc731",profile:"relationBrand",kind:"getter",probes:3}],
  ["test/language/expressions/in/private-field-presence-field-shadowed.js",{sha256:"2f1d4738fafea241a9265776ee14f909ffe9f9f4b3d93534dc50a41cef1bac70",profile:"relationBrand",kind:"nestedField",probes:2}],
  ["test/language/expressions/in/private-field-presence-field.js",{sha256:"7069ea745b4a0274b710e026c30375dde4042d1974a8ae2ef21f6408882d5e72",profile:"relationBrand",kind:"field",probes:2}],
  ["test/language/expressions/in/private-field-presence-method-shadowed.js",{sha256:"b37b7f0cc6aef9c99a1e026e738c2a56a76a41caf381d8fbdfa67c8e676adda4",profile:"relationBrand",kind:"nestedMethod",probes:4}],
  ["test/language/expressions/in/private-field-presence-method.js",{sha256:"107d99274dc1f33a1104fa947a34ffd9d791195e668ba3430f0b07a69859e708",profile:"relationBrand",kind:"method",probes:3}],
  ["test/language/expressions/in/private-field-rhs-await-absent.js",{sha256:"36fe1cb7cd2c44e7b17f6d02d298022c261ca4097023ee193f1f21f8fd06b2c7",profile:"relationBrand",kind:"awaitName",probes:2}],
  ["test/language/expressions/in/private-field-rhs-yield-present.js",{sha256:"8a0557d2158951e50b291542c2d3847399b6aa26509aff59d59bb11d28886d74",profile:"relationBrand",kind:"hiddenYield",probes:2}],
  ["test/language/expressions/in/rhs-yield-absent-non-strict.js",{sha256:"118d16f1c3e2a36213cb3f4d8e202065494d410a992928c5dee9b8b9df68720a",profile:"relationBrandSloppy",kind:"yieldName",probes:2}],
  ["test/language/expressions/in/rhs-yield-present.js",{sha256:"33bbdc1f8c018145558e87f3fd85e70557d91aefd211e7146baab9918093bc68",profile:"relationBrand",kind:"yield",probes:2}],
]);

function yielded(row,mode,spec,source) {
  const { path } = row;
  instrument(row,mode,spec,source,ctx => {
    const inspect = code => new Script(code).runInContext(ctx,{timeout:1000});
    const proto = inspect("Object.getPrototypeOf((function*(){}).prototype)");
    const steps = [];
    proto.next = new Proxy(proto.next,{
      apply(fn,self,args) {
        const result = Reflect.apply(fn,self,args);
        steps.push([self,args.length,args[0],result.done,result.value,result]);
        return result;
      }
    });
    return result => {
      assert.equal(result,undefined,path);
      assert.equal(steps.length,4,path);
      const first = inspect("iter1"), second = inspect("iter2");
      assert.notEqual(first,second,path);
      assert.equal(new Set(steps.map(step => step[5])).size,4,path);
      for (const [i,[self,count,value,done,answer]] of steps.entries()) {
        const active = i%2 === 1;
        assert.equal(self,i < 2 ? first : second,path);
        assert.equal(count,Number(active),path);
        assert.equal(done,active,path);
        assert.equal(answer,active ? i === 1 : undefined,path);
        if (!active) continue;
        if (spec.kind === "hiddenYield") {
          assert.equal(Object.getPrototypeOf(value),i === 1 ? inspect("C.prototype") : ctx.Object.prototype,path);
        } else {
          assert.equal(Object.hasOwn(value,""),i === 1,path);
          if (i === 1) assert.equal(value[""],0,path);
        }
      }
    };
  });
}

function install(ctx,row,mode,spec,source) {
  const { path } = row, { kind, probes } = spec;
  const nested = kind.startsWith("nested"), counted = ["nestedMethod","nestedGetter","method","getter"].includes(kind);
  const expected = nested && counted ? [false,0,true,0] : counted ? [false,true,0] :
    ["nestedField","field"].includes(kind) ? [false,true] : [true,false];
  const clean = noFailure(ctx,path);
  const inspect = code => new Script(code).runInContext(ctx,{timeout:1000});
  const base = ctx.Object.prototype;
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.ok(seen < expected.length,path);
      const answer = expected[seen++];
      const message = nested && answer === 0;
      assert.equal(args.length,message ? 3 : 2,path);
      if (message) assert.equal(typeof args[2],"string",path);
      assert.equal(args[0],answer,path); assert.equal(args[1],answer,path);
      const result = Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  return result => {
    clean();
    assert.equal(result,undefined,path);
    assert.equal(seen,probes,path);
    if (nested) {
      const child = inspect("Child"), parent = inspect("Parent");
      assert.notEqual(child,parent,path);
      assert.equal(Object.getPrototypeOf(child.prototype),base,path);
      assert.equal(Object.getPrototypeOf(parent.prototype),base,path);
      assert.equal(typeof child.isNameIn,"function",path);
      if (counted) {
        assert.equal(inspect("parentCount"),0,path);
        assert.equal(inspect("childCount"),0,path);
      }
    } else if (counted) {
      assert.equal(inspect("count"),0,path);
    } else if (kind === "yieldName") {
      assert.equal(Object.getPrototypeOf(ctx.yield),base,path);
      assert.equal("" in ctx.yield,false,path);
    } else if (kind === "awaitName") {
      assert.equal(typeof ctx.await,"function",path);
      assert.equal(Object.getPrototypeOf(inspect("value")),base,path);
    } else if (kind === "hiddenYield" || kind === "yield") {
      yielded(row,mode,spec,source);
    }
  };
}

function profile(name) {
  return makeObserver(new Map([...cases].filter(([,entry]) => entry.profile === name)),install);
}
export const relationBrand = profile("relationBrand");
export const relationBrandSloppy = profile("relationBrandSloppy");
