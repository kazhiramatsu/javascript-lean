import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-of/head-expr-obj-iterator-method.js",{"sha256":"21cf956d6c3090cc459e6de3ef59554fbb9aa1409358f7877cc868bfc688a0ba","kind":"head-expr-obj-iterator-method"}],
  ["test/language/statements/for-of/head-expr-primitive-iterator-method.js",{"sha256":"b6169e1c50c9def269efffa6f00ab00bf9597333ecc9697b58cade523f25fca5","kind":"head-expr-primitive-iterator-method"}],
  ["test/language/statements/for-of/head-expr-to-obj.js",{"sha256":"d43660aee8a5f889146559b472711a0633a886ea226426a339f4abc11584e2dc","kind":"head-expr-to-obj"}],
  ["test/language/statements/for-of/iterator-as-proxy.js",{"sha256":"e8d454efe63d300d0c975e4b7e6991fae07454a41ee379d85fe4afcd38284063","kind":"iterator-as-proxy"}],
  ["test/language/statements/for-of/iterator-next-reference.js",{"sha256":"603b59ab0fff792aedd1ff6d383eece75aee2e3d6bb8bb4c77d37026df637b04","kind":"iterator-next-reference"}],
  ["test/language/statements/for-of/iterator-next-result-done-attr.js",{"sha256":"4734a91e0130616fba848a09b5dc04e75af3f37f96729c79a79f8aced55bab4b","kind":"iterator-next-result-done-attr"}],
  ["test/language/statements/for-of/iterator-next-result-type.js",{"sha256":"ec16ac5f88189bfbfcc8878fc4379c8104751f0f07e74358be940921b6b2efe0","kind":"iterator-next-result-type"}],
  ["test/language/statements/for-of/iterator-next-result-value-attr.js",{"sha256":"c3ca2558a16c5b6b16217c2d00dd4a461f572fe8ca1cfa9b08506ece402b0cc0","kind":"iterator-next-result-value-attr"}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForOfResult,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

const expected = {
  "head-expr-obj-iterator-method": ["TypeError"],
  "head-expr-primitive-iterator-method": ["TypeError","TypeError"],
  "head-expr-to-obj": ["TypeError","TypeError"],
  "iterator-as-proxy": [23,1],
  "iterator-next-reference": [45,1,1],
  "iterator-next-result-done-attr": [1,1,1,1,0,0,1,1,1,1,0,0,0,0],
  "iterator-next-result-type": [...Array(8).fill("TypeError"),23,1],
  "iterator-next-result-value-attr": [45,1,23,1],
};

function monitorForOfResult(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(spec,cases.get(path),path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  const { kind } = spec;
  const typeError = inspect(ctx,"TypeError");
  const calls = [];
  for (const method of ["throws","sameValue"]) {
    ctx.assert[method] = new Proxy(ctx.assert[method],{
      apply(fn,receiver,args) {
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        assert.equal(args.length,2,path);
        if (method === "throws") {
          assert.equal(args[0],typeError,path);
          assert.equal(typeof args[1],"function",path);
          calls.push("TypeError");
        } else {
          assert.equal(args[0],args[1],path);
          assert.equal(typeof args[0],"number",path);
          calls.push(args[0]);
        }
        return result;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.deepEqual(calls,expected[kind],path);
    if (kind.startsWith("head-expr-")) {
      assert.equal(ctx.x,undefined,path);
    } else if (kind === "iterator-next-reference") {
      assert.equal(ctx.x,45,path);
      assert.equal(ctx.iterationCount,1,path);
      assert.equal(ctx.loadNextCount,1,path);
      assert.equal(inspect(ctx,`
        (() => {
          const d = Object.getOwnPropertyDescriptor(iterator,"next");
          if (!d.configurable || d.enumerable || !d.get) return false;
          try { iterator.next; } catch (e) { return e.constructor === Test262Error; }
          return false;
        })()
      `),true,path);
      assert.equal(ctx.loadNextCount,1,path);
    } else if (kind === "iterator-next-result-done-attr") {
      assert.equal(ctx.i,0,path);
      assert.equal(ctx.x,null,path);
    } else {
      assert.equal(ctx.x,23,path);
      assert.equal(ctx.i,1,path);
      if (kind === "iterator-as-proxy") assert.equal(ctx.nextResult,ctx.lastResult,path);
    }
  };
}
