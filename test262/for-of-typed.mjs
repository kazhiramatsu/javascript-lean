import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-of/float32array-mutate.js",{"sha256":"dfdabd12e62aba92e569802ad84bbd76ed1dbdcd498a66fb1d7539d77306d62b","ctor":"Float32Array","mutate":true}],
  ["test/language/statements/for-of/float32array.js",{"sha256":"90355d39389f9fc806d9174f58ba3d9fd7711e7921f4fcfc540a45b07da22f1b","ctor":"Float32Array","mutate":false}],
  ["test/language/statements/for-of/float64array-mutate.js",{"sha256":"dccdc2017ead02a9dbff55f8565c1775ebeac4d1ba5fd616a74b5f99acec91aa","ctor":"Float64Array","mutate":true}],
  ["test/language/statements/for-of/float64array.js",{"sha256":"ca193a7a5ca3ba5985ac2a6e57ed9124c4caa2cefa844c699112b056da4780ba","ctor":"Float64Array","mutate":false}],
  ["test/language/statements/for-of/int16array-mutate.js",{"sha256":"eaec225d66ed6c019bf4d4acb5b6119bfae37a7800476c137a1ce83b53c3c3ee","ctor":"Int16Array","mutate":true}],
  ["test/language/statements/for-of/int16array.js",{"sha256":"860ffe0a3c7b200561a89437f5a349bab11551efe7e08c2e1e3dc2c7d7197d58","ctor":"Int16Array","mutate":false}],
  ["test/language/statements/for-of/int32array-mutate.js",{"sha256":"e25846cf211e3ae6cd06bf83940b81f354af51ca901a8efa61a110c8c6dc43d4","ctor":"Int32Array","mutate":true}],
  ["test/language/statements/for-of/int32array.js",{"sha256":"7be352ffa35764ef9c497b44b585a911a75ab585843f7d8df842b7dc6a401699","ctor":"Int32Array","mutate":false}],
  ["test/language/statements/for-of/int8array-mutate.js",{"sha256":"842735ce6c5e11774658224750503759a7df9d8780cd31d9b990c32bfa7bac46","ctor":"Int8Array","mutate":true}],
  ["test/language/statements/for-of/int8array.js",{"sha256":"3794e9f2fe201e17d56b0927d002aa088e00c83b0c9ad7e51efdca2ee6c57e33","ctor":"Int8Array","mutate":false}],
  ["test/language/statements/for-of/uint16array-mutate.js",{"sha256":"444b665a468065ea138eee5047210c38dc8b72b6be1586b831beaa951e7ddeae","ctor":"Uint16Array","mutate":true}],
  ["test/language/statements/for-of/uint16array.js",{"sha256":"124fa0f6be7870c7d268afa5d383d35c935e4ba61f73b148a012a4ad3cc1ac51","ctor":"Uint16Array","mutate":false}],
  ["test/language/statements/for-of/uint32array-mutate.js",{"sha256":"faa450e266c6597723dc5c3d062b163b40e50093bd1229b7450035d2f8011281","ctor":"Uint32Array","mutate":true}],
  ["test/language/statements/for-of/uint32array.js",{"sha256":"cc6efe8b955bf13915ab5e6bcad6a584fc5478190b3ce7d9b66b35b0d951675b","ctor":"Uint32Array","mutate":false}],
  ["test/language/statements/for-of/uint8array-mutate.js",{"sha256":"01d9b4159df4bafc7b480a74531130f8ab0d9d7aba99b01dcfa555cae64623e6","ctor":"Uint8Array","mutate":true}],
  ["test/language/statements/for-of/uint8array.js",{"sha256":"448fbb90398761cdf57de61d0175885544d5afada9b2d1c8f1ab25d864c4a0f1","ctor":"Uint8Array","mutate":false}],
  ["test/language/statements/for-of/uint8clampedarray-mutate.js",{"sha256":"ba5637aedb5aa830331744bad6017680200ef4714373fb780352cf363f6cd64b","ctor":"Uint8ClampedArray","mutate":true}],
  ["test/language/statements/for-of/uint8clampedarray.js",{"sha256":"40046069d0fde8fe12c48bcc0bdc9285c454b4c889bb993630ad72a31eaa2a05","ctor":"Uint8ClampedArray","mutate":false}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForOfTyped,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function monitorForOfTyped(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(spec,cases.get(path),path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const ctor = inspect(ctx,spec.ctor);
  const initial = [3,2,4,1];
  const final = [3,spec.mutate ? 64 : 2,4,1];
  const labels = ["first","second","third","fourth"];
  const observations = [];
  let view;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      if (!view) view = ctx.array;
      assert.equal(view,ctx.array,path);
      assert.equal(Object.getPrototypeOf(view),ctor.prototype,path);
      assert.equal(view.length,4,path);
      assert.equal(view.byteLength,4 * ctor.BYTES_PER_ELEMENT,path);
      assert.equal(view.byteOffset,0,path);
      assert.equal(view.buffer.byteLength,view.byteLength,path);
      observations.push({
        args:Array.from(args),
        queue:labels.map(name => ctx[name]),
        buffer:Array.from(view),
        count:ctx.iterationCount,
        current:ctx.x
      });
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(observations.length,5,path);
    for (let i = 0; i <= 4; i++) {
      const value = i < 4 ? final[i] : 4;
      assert.deepEqual(observations[i],{
        args:[value,value],
        queue:final.slice(i).concat(Array(i).fill(null)),
        buffer:i === 0 ? initial : final,
        count:i,
        current:final[Math.min(i,3)]
      },path);
    }
  };
}
