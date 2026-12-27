import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-of/break-from-catch.js",{"sha256":"fb9b63ebb0ddd7f6f5a6965c68f5ea9c68f379ba2526f329d66112bae10c6a99","kind":"break","count":1,"loop":false}],
  ["test/language/statements/for-of/break-from-finally.js",{"sha256":"c68e34fd225bfff770ece8604dcf03d33d13c30de0c5bb851c74c251730eb9b8","kind":"break","count":1,"loop":false}],
  ["test/language/statements/for-of/break-from-try.js",{"sha256":"f5205c19f2c0afc5ae11c438c365f645821e0a4a65145230cef3cbf538fb191e","kind":"break","count":1,"loop":false}],
  ["test/language/statements/for-of/break-label-from-catch.js",{"sha256":"482dc4b482430c3bc9b305494889b40cdf438f186cf7091b51da04df0bed5fca","kind":"break","count":1,"loop":false}],
  ["test/language/statements/for-of/break-label-from-finally.js",{"sha256":"c7ee9a0b458a1b1138b8293afc9a92eebd0c90caaa463faf2b287d5d531a9168","kind":"break","count":1,"loop":false}],
  ["test/language/statements/for-of/break-label-from-try.js",{"sha256":"0f7678ddd08bef1524170f5a6f46519ebe0e4c79feeeb5be6bf88fa4f20ce661","kind":"break","count":1,"loop":false}],
  ["test/language/statements/for-of/break-label.js",{"sha256":"49ba2c77ec23c8a05cd21c0a6c49896679db425858c8d71f756649b0b777a1c2","kind":"break","count":1,"loop":false}],
  ["test/language/statements/for-of/break.js",{"sha256":"5331852feab2a9617d991b764ae164cd122798b6aacec0a35b3b07a2773c1daf","kind":"break","count":1,"loop":false}],
  ["test/language/statements/for-of/continue-from-catch.js",{"sha256":"bd9f8fcabd9369ed83324a2353e6e594e06390eb3cf2af9bf90885f48906823e","kind":"continue","count":2,"loop":false}],
  ["test/language/statements/for-of/continue-from-finally.js",{"sha256":"1b94426fdef2c6197afde246ee23ab3f914e4d5437c4d630af8820dcef02ece8","kind":"continue","count":2,"loop":false}],
  ["test/language/statements/for-of/continue-from-try.js",{"sha256":"f3bf76b0d60582d489ea0074bc8d7e5e2f321b527ec47602468700c42b1e2a66","kind":"continue","count":2,"loop":false}],
  ["test/language/statements/for-of/continue-label-from-catch.js",{"sha256":"e8d3dfbe050acf5967401008c0909d859698232275c5cf6fcdb21eebb13784bb","kind":"continue","count":1,"loop":true}],
  ["test/language/statements/for-of/continue-label-from-finally.js",{"sha256":"849a2b8780f31ed38a87cde48995af66b4349e58a4dbf25346402b95df424775","kind":"continue","count":1,"loop":true}],
  ["test/language/statements/for-of/continue-label-from-try.js",{"sha256":"0cdc01ce3602d03dad60fc3efeadf2e9f71ff8bc4b35a4555633c956d4465d59","kind":"continue","count":1,"loop":true}],
  ["test/language/statements/for-of/continue-label.js",{"sha256":"4ae1994d60c57409dc521abc8b4f108a58d51eb3fb754e5c751358f6435cdedd","kind":"continue","count":1,"loop":true}],
  ["test/language/statements/for-of/continue.js",{"sha256":"e392943c73563c4ae546afe4d4a79e0d1dac1b5194a84ca32de2438e780d89bc","kind":"continue","count":2,"loop":false}],
  ["test/language/statements/for-of/return-from-catch.js",{"sha256":"ec6c62e94863c5950358488d240cb4ca69b0782482fc52473204c6dce567d439","kind":"return","count":1,"loop":false}],
  ["test/language/statements/for-of/return-from-finally.js",{"sha256":"63e9b24d8cea1ee526f4f94bccd22ce3282a54bc195a5bf16fd8bbea6b749198","kind":"return","count":1,"loop":false}],
  ["test/language/statements/for-of/return-from-try.js",{"sha256":"f77ac9b62cf4917bc163a17ba3f9ab114b86bc93e0ca28471dd5f214c27024b8","kind":"return","count":1,"loop":false}],
  ["test/language/statements/for-of/return.js",{"sha256":"b38850f56304ae8a4f677164c53d75a5b7f6d18fa7d5084ff11dfc15cedaf739","kind":"return","count":1,"loop":false}],
  ["test/language/statements/for-of/throw-from-catch.js",{"sha256":"d8d9439f64b80bafcc2424db88a5258508fc129dd763081b748f51b3bf45af30","kind":"throw","count":1,"loop":false}],
  ["test/language/statements/for-of/throw-from-finally.js",{"sha256":"58fc041b3b0d9602667d9c6676562145b6e5ae010debf7786d8e61760b1c193b","kind":"throw","count":1,"loop":false}],
  ["test/language/statements/for-of/throw.js",{"sha256":"96a14b5620e6fc7b65413f92786c86fbaff7bd9c7c59439e5a271ddf77a16c00","kind":"throw","count":1,"loop":false}],
]);

export const forOfAbruptFor = path => cases.has(path) ? "forOfAbrupt" : undefined;

export function forOfAbruptPlan(row,source) {
  const spec = forOfAbruptMetadata(row);
  assert.equal(createHash("sha256").update(source).digest("hex"),spec.sha256,row.path);
  return spec;
}

export function forOfAbruptMetadata(row) {
  const { path } = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.includes,row.modes,row.harness],
    ["positive",null,[],[],["sloppy","strict"],["assert.js","sta.js"]],path);
  return spec;
}

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

export function monitorForOfAbrupt(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  const { kind,count,loop } = spec;
  const calls = [];
  for (const name of ["throws","sameValue"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{
      apply(fn,receiver,args) {
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        assert.equal(args.length,2,path);
        if (name === "throws") {
          assert.equal(args[0],ctx.CustomError,path);
          assert.equal(typeof args[1],"function",path);
          calls.push(["throws"]);
        } else {
          calls.push(["sameValue",...args]);
        }
        return result;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    const expected = [];
    if (kind === "throw") expected.push(["throws"]);
    if (kind === "return") expected.push(["sameValue",34,34]);
    expected.push(["sameValue",count,count]);
    assert.deepEqual(calls,expected,path);
    assert.equal(ctx.i,count,path);
    if (loop) assert.equal(ctx.loop,false,path);
    if (kind === "return") assert.equal(ctx.result,34,path);
    if (kind === "throw") assert.equal(ctx.error.constructor,ctx.CustomError,path);
    if (kind === "continue" || kind === "break") assert.equal(ctx.x,1,path);
    else assert.equal("x" in ctx,false,path);
    const exhausted = inspect(ctx,`
      (() => {
        const final = iterator.next();
        return final.done === true && final.value === undefined;
      })()
    `);
    assert.equal(exhausted,true,path);
    assert.equal(ctx.i,count,path);
  };
}
