import assert from "node:assert/strict";

const cases = new Map([
  ["test/language/statements/for-of/generator.js",{"sha256":"6843d27c3587d773456fbbb413288efe294ef24240ee5b39888f09b6fd20a720","kind":"generator","probes":4}],
  ["test/language/statements/for-of/generic-iterable.js",{"sha256":"f798410f6bb869a505b66998df95737ed2c8cbb53016130b1fc69626a7fbfd9f","kind":"generic-iterable","probes":4}],
  ["test/language/statements/for-of/nested.js",{"sha256":"d518612957802b73c27184ad6e70fa79efe4249501dbbaa407b0a7af41be91e9","kind":"nested","probes":9}],
  ["test/language/statements/for-of/string-astral-truncated.js",{"sha256":"95a140c9b81ed4ec6aaf8bae47c5f42ed48098cade766c6539b7b188a4c685d9","kind":"string-astral-truncated","probes":5}],
  ["test/language/statements/for-of/string-astral.js",{"sha256":"2f7b1a7b8aad5817f0d8342d618f2d8b83f157e810a465da4045aa9c5634d3ba","kind":"string-astral","probes":5}],
  ["test/language/statements/for-of/string-bmp.js",{"sha256":"9a663582e36a7ea8f84e2864c88c6b0b87535607cfc7df7a29c20e9b8e8b2d06","kind":"string-bmp","probes":4}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForOfValues,
};

const strings = new Map([
  ["string-bmp",["a","b","c"]],
  ["string-astral",["a","\ud801\udc28","b","\ud801\udc28"]],
  ["string-astral-truncated",["a","\ud801","b","\ud801"]]
]);

function monitorForOfValues(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  const { kind,probes } = spec;
  const texts = strings.get(kind);
  const labels = ["first","second","third","fourth"];
  const inputs = kind === "generator" ? [2,4,8] : [2,4,6];
  let count = 0;
  let outer;
  const inner = [];
  function generation(cursor) {
    assert.equal(Object.getPrototypeOf(cursor),ctx.values.prototype,path);
    assert.equal(cursor[Symbol.iterator](),cursor,path);
  }
  function nested() {
    if (count === 0) outer = ctx.outerIterable;
    assert.equal(ctx.outerIterable,outer,path);
    generation(outer);
    const i = Math.floor(count/4);
    const phase = count % 4;
    if (count === 8) {
      assert.equal(ctx.i,2,path);
      assert.equal(ctx.j,2,path);
      assert.equal(ctx.x,7,path);
      assert.equal(ctx.y,7,path);
      return 2;
    }
    const current = [3,7][i];
    assert.equal(ctx.x,current,path);
    if (phase === 0) {
      assert.equal(ctx.i,i,path);
      assert.equal(ctx.expectedOuter,current,path);
      return current;
    }
    assert.equal(ctx.i,i+1,path);
    assert.equal(ctx.expectedOuter,7,path);
    if (phase === 1) {
      generation(ctx.innerIterable);
      assert.notEqual(ctx.innerIterable,outer,path);
      assert.ok(!inner.includes(ctx.innerIterable),path);
      inner.push(ctx.innerIterable);
    }
    assert.equal(ctx.innerIterable,inner[i],path);
    const j = phase-1;
    assert.equal(ctx.j,j,path);
    assert.equal(ctx.y,j === 0 ? 3 : 7,path);
    assert.equal(ctx.expectedInner,j === 0 ? 3 : 7,path);
    return j === 2 ? 2 : ctx.y;
  }
  function plain() {
    if (count === 0) outer = ctx.iterable;
    assert.equal(ctx.iterable,outer,path);
    if (kind === "generator") generation(outer);
    else assert.equal(typeof outer[Symbol.iterator],"function",path);
    assert.equal(ctx.i,count,path);
    assert.equal(ctx.x,inputs[Math.min(count,inputs.length-1)],path);
    assert.deepEqual(Array.from(ctx.expected),inputs,path);
    return inputs[count] ?? inputs.length;
  }
  function characters() {
    assert.equal(ctx.string,texts.join(""),path);
    assert.equal(ctx.iterationCount,count,path);
    assert.equal(ctx.value,texts[Math.min(count,texts.length-1)],path);
    const queue = labels.slice(0,texts.length).map(k=>ctx[k]);
    assert.deepEqual(queue,texts.slice(count).concat(Array(count).fill(null)),path);
    return texts[count] ?? texts.length;
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      const ret = Reflect.apply(fn,receiver,args);
      assert.equal(ret,undefined,path);
      assert.ok(count < probes,path);
      const expected = kind === "nested" ? nested() : texts ? characters() : plain();
      assert.deepEqual(Array.from(args),[expected,expected],path);
      count++;
      return ret;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(count,probes,path);
    if (kind === "nested") assert.equal(inner.length,2,path);
  };
}
