import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-of/array-contract-expand.js",{"sha256":"d02034ae25dd95ee962db83eb18a872f7042dcf5b247f01ecba1b420fcd9be51","kind":"array","effect":"contract-expand","queue":true,"count":2,"probes":3}],
  ["test/language/statements/for-of/array-contract.js",{"sha256":"de06ee4e4896f278e73ff3dc33a23a05694351e48e2d20d081c284afb19cd071","kind":"array","effect":"contract","queue":false,"count":1,"probes":2}],
  ["test/language/statements/for-of/array-expand-contract.js",{"sha256":"466044ddc9d5806596b19a5ebdee86d60fb2b51201c0abe35bd5ddb1b8f2fdb2","kind":"array","effect":"expand-contract","queue":false,"count":1,"probes":2}],
  ["test/language/statements/for-of/array-expand.js",{"sha256":"80e8eaf8af54d92f4ecadc923eec420f3335541a56a8fef6589c16feb89b2719","kind":"array","effect":"expand","queue":true,"count":2,"probes":3}],
  ["test/language/statements/for-of/map-contract-expand.js",{"sha256":"504a78e5806638a2d8efa5f750446a287d6fd803c25115b18a27d07c4272dae3","kind":"map","effect":"contract-expand","queue":true,"count":2,"probes":5}],
  ["test/language/statements/for-of/map-contract.js",{"sha256":"712b1c4af882aa888084757f94351c2aa5bc9f0dce18cabd93aa22ac8d55e837","kind":"map","effect":"contract","queue":false,"count":1,"probes":3}],
  ["test/language/statements/for-of/map-expand-contract.js",{"sha256":"7a5bbc0b7f4bf90981236a99b0f2eb532f042d994fac109d3ee9c0c4e79864cc","kind":"map","effect":"expand-contract","queue":false,"count":1,"probes":3}],
  ["test/language/statements/for-of/map-expand.js",{"sha256":"fbd1e66f9a9039dfc2fb34e784604e55c54ef550962709107b0653a11745da3c","kind":"map","effect":"expand","queue":true,"count":2,"probes":5}],
  ["test/language/statements/for-of/map.js",{"sha256":"27936b997f543861b35b205bc97dafaf5c3f125fd68ced47b38ee7a2b582a783","kind":"map","effect":"plain","queue":true,"count":4,"probes":9}],
  ["test/language/statements/for-of/set-contract-expand.js",{"sha256":"46d097d19f3b0c8dc8abd832da895f364fcbf912440b9f7349614d861b6afe34","kind":"set","effect":"contract-expand","queue":true,"count":2,"probes":3}],
  ["test/language/statements/for-of/set-contract.js",{"sha256":"a1c855a8fe5ff0c09c1d2045b0d415f0615d65284069c5927c9ef640ef61a44d","kind":"set","effect":"contract","queue":false,"count":1,"probes":2}],
  ["test/language/statements/for-of/set-expand-contract.js",{"sha256":"55b9470a701dacb7d2323518c8a7f8f7800280ffccc9023a219ac96e7f4c1ba5","kind":"set","effect":"expand-contract","queue":false,"count":1,"probes":2}],
  ["test/language/statements/for-of/set-expand.js",{"sha256":"31f616b469b7bb562b1a002f1f3bc297491da70aeb1db2c475ff771b88078227","kind":"set","effect":"expand","queue":true,"count":2,"probes":3}],
  ["test/language/statements/for-of/set.js",{"sha256":"0908810f6190bf03621e24e5325da5530d1fe2cd67ababe89d7f9bf968db17a9","kind":"set","effect":"plain","queue":true,"count":8,"probes":9}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForOfLive,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"for-of-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function monitorForOfLive(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(spec,cases.get(path),path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const { kind,effect,queue,count,probes } = spec;
  const pair = kind === "map";
  const plain = effect === "plain";
  const prototype = inspect(ctx,({ array:"Array", map:"Map", set:"Set" })[kind] + ".prototype");
  const objectPrototype = inspect(ctx,"Object.prototype");
  const arrayPrototype = inspect(ctx,"Array.prototype");
  const positions = ["first","second","third","fourth","fifth","sixth","seventh","eight"];
  const labels = queue ? positions.slice(0,count) : [];
  const obj = Symbol("unique object");
  const full = plain
    ? pair ? [[0,"a"],[true,false],[null,undefined],[NaN,obj]]
           : [0,"a",true,false,null,undefined,NaN,obj]
    : pair ? [[0,"a"],[1,"b"]] : [0,1];
  const start = effect.startsWith("expand") ? full.slice(0,1) : full;
  const finish = full.slice(0,count);
  const width = pair ? 2 : 1;
  const heads = [];
  let initialQueue;
  let empty;
  let data;
  let observations = 0;
  function normalize(v) {
    if (plain && v === empty) return obj;
    if (pair && Array.isArray(v)) {
      assert.equal(Object.getPrototypeOf(v),arrayPrototype,path);
      assert.equal(v.length,2,path);
      return Array.from(v,normalize);
    }
    return v;
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const actual = Reflect.apply(fn,receiver,args);
      assert.equal(actual,undefined,path);
      if (observations === 0) {
        data = ctx[kind];
        initialQueue = labels.map(name => ctx[name]);
        if (plain) {
          empty = ctx.obj;
          assert.equal(Object.getPrototypeOf(empty),objectPrototype,path);
          assert.deepEqual(Reflect.ownKeys(empty),[],path);
        }
      }
      assert.equal(ctx[kind],data,path);
      assert.equal(Object.getPrototypeOf(data),prototype,path);
      if (plain) assert.equal(ctx.obj,empty,path);
      assert.ok(observations < probes,path);
      const i = Math.floor(observations / width);
      const column = observations % width;
      const last = i === count;
      assert.equal(ctx.iterationCount,i,path);
      const head = finish[last ? i-1 : i];
      const arg = last ? count : pair ? head[column] : head;
      assert.deepEqual(Array.from(args,normalize),[arg,arg],path);
      assert.deepEqual(normalize(ctx.x),head,path);
      if (pair) {
        if (column === 0 && !last) {
          assert.ok(!heads.includes(ctx.x),path);
          assert.ok(!initialQueue.includes(ctx.x),path);
          heads.push(ctx.x);
        }
        assert.equal(ctx.x,heads.at(-1),path);
      }
      for (const [j,name] of labels.entries()) {
        const pos = i+j;
        const expected = pos < count ? finish[pos] : null;
        assert.deepEqual(normalize(ctx[name]),expected,path);
        if (pos < count) assert.ok(Object.is(ctx[name],initialQueue[pos]),path);
      }
      assert.deepEqual(Array.from(data,normalize),i === 0 ? start : finish,path);
      observations++;
      return actual;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(observations,probes,path);
    assert.equal(ctx.iterationCount,count,path);
    assert.equal(ctx[kind],data,path);
    assert.deepEqual(Array.from(data,normalize),finish,path);
  };
}
