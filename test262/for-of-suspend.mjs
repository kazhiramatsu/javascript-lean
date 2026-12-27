import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-of/yield-from-catch.js",{"sha256":"da68e2f46ff6d25998681b6e588d1f0b67c805eae8780c734756d52a87b233e2","guarded":true,"star":false}],
  ["test/language/statements/for-of/yield-from-finally.js",{"sha256":"c1104f2586845628d361a41f96cd7ed7ce639366b2d4d2512e2b6b42a472c458","guarded":true,"star":false}],
  ["test/language/statements/for-of/yield-from-try.js",{"sha256":"93d4293af9aed888c57450de95be56f1e11209c01b8a3ca497769eb493387a64","guarded":true,"star":false}],
  ["test/language/statements/for-of/yield-star-from-catch.js",{"sha256":"e57f1083c6e4363f926010756cd68f038128b45c21a614a9d0c3f01d95974e5f","guarded":true,"star":true}],
  ["test/language/statements/for-of/yield-star-from-finally.js",{"sha256":"24569784c25e0bcaf4cbaae241d1d2bb022d8cbd10fc3dd335b02bdae00a2e3f","guarded":true,"star":true}],
  ["test/language/statements/for-of/yield-star-from-try.js",{"sha256":"880d67fd8b86d946353c4ae6642c3b822f36ff7232667368ef69a837ee902f14","guarded":true,"star":true}],
  ["test/language/statements/for-of/yield-star.js",{"sha256":"cf66e17843df45f26089101d1ba11cb12b59f64d92d208ba15ae056d3e5429ae","guarded":false,"star":true}],
  ["test/language/statements/for-of/yield.js",{"sha256":"2a4050262414a67c03d9e356045d7253fac29f476d8ca83c1826ba1615e46fd6","guarded":false,"star":false}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForOfSuspend,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

const ordinal = ["First","Second","Third","Fourth","Fifth"];

function expected(spec) {
  const width = spec.star ? 2 : 1;
  const probes = [];
  for (let turn = 0; turn <= 2 * width; turn++) {
    const finished = turn === 2 * width;
    const exited = Math.floor(turn / width);
    const entered = finished ? 2 : exited + 1;
    const values = [entered,exited];
    const labels = ["pre-yield","post-yield"];
    if (spec.guarded) {
      values.push(exited);
      labels.push("post-try");
    }
    values.push(finished ? 1 : 0);
    labels.push("post-for-of");
    values.forEach((value,index) => {
      const message = ordinal[turn] + " iteration: " + labels[index];
      probes.push({args:[value,value,message],state:values});
    });
  }
  return probes;
}

function monitorForOfSuspend(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(spec,cases.get(path),path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  const plan = expected(spec);
  const names = spec.guarded ? ["i","j","k","l"] : ["i","j","k"];
  const snapshot = () => names.map(name => ctx[name]);
  const observed = [];
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const state = snapshot();
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      observed.push({args:Array.from(args),state});
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.deepEqual(observed,plan,path);
    assert.deepEqual(snapshot(),plan.at(-1).state,path);
    const exhausted = inspect(ctx,`
      (() => {
        const outer = controlIterator.next();
        const data = dataIterator.next();
        return outer.done === true && outer.value === undefined &&
          data.done === true && data.value === undefined;
      })()
    `);
    assert.equal(exhausted,true,path);
    assert.deepEqual(snapshot(),plan.at(-1).state,path);
  };
}
