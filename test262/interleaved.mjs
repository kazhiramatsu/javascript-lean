import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { types } from "node:util";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/expressions/await/async-await-interleaved.js",{"sha256":"a5e1013628cfabafc573a1e9633621abaaeaeffc8571026d93293e430371048e","kind":"pair"}],
  ["test/language/expressions/await/async-generator-interleaved.js",{"sha256":"18ffbc05319c2aaed227c15fbfb881a087412bee4a85bf4abbbd9fc2828f7104","kind":"generator"}],
  ["test/language/expressions/await/for-await-of-interleaved.js",{"sha256":"93c68dc3bdf1803a9e556fb35a87e1a1d7ca9ae4880a384f629e6c1de79a56bf","kind":"walk"}],
]);

export function interleavedMetadata(row,source) {
  const {path} = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(row.sha256,spec.sha256,path);
  if (source !== undefined) {
    assert.equal(createHash("sha256").update(source).digest("hex"),spec.sha256,path);
  }
  assert.deepEqual([row.phase,row.type,row.flags,row.includes,row.modes,row.harness],
    ["positive",null,["async"],["compareArray.js"],["sloppy","strict"],
      ["assert.js","sta.js","doneprintHandle.js","compareArray.js"]],path);
}

function inspect(ctx,src) {
  return new Script(src,{ filename:"interleaved-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

const expected = {
  pair: ["Await: 1","Promise: 1","Await: 2","Promise: 2"],
  generator: ["await",1,"await",2],
  walk: ["Promise: 6","Promise: 5","Await: 3","Promise: 4","Promise: 3",
         "Await: 2","Promise: 2","Promise: 1","Await: 1","Promise: 0"],
};

export function monitorInterleaved(ctx,path) {
  const {kind} = cases.get(path);
  const events = [];
  const premise = expected[kind];
  const proto = inspect(ctx,"Promise.prototype");
  const functions = {compareArray:ctx.assert.compareArray, $DONE:ctx.$DONE};
  for (const [name,fn] of Object.entries(functions)) {
    const target = name === "$DONE" ? ctx : ctx.assert;
    assert.equal(typeof fn,"function",path);
    target[name] = new Proxy(fn,{
      apply(original,receiver,args) {
        const record = { name,args };
        events.push(record);
        if (name === "compareArray") {
          record.actual = Array.from(args[0]);
          record.expected = Array.from(args[1]);
        }
        record.result = Reflect.apply(original,receiver,args);
        return record.result;
      }
    });
  }
  return result => {
    assert.ok(types.isPromise(result),path);
    assert.equal(Object.getPrototypeOf(result),proto,path);
    assert.deepEqual(events.map(e => e.name),["compareArray","$DONE"],path);
    const [comparison,done] = events;
    const values = inspect(ctx,"[actual,expected]");
    assert.equal(comparison.args.length,3,path);
    assert.equal(comparison.args[0],values[0],path);
    assert.equal(comparison.args[1],values[1],path);
    assert.notEqual(values[0],values[1],path);
    assert.equal(comparison.args[2],"Async/await and promises should be interleaved",path);
    assert.deepEqual(comparison.actual,premise,path);
    assert.deepEqual(comparison.expected,premise,path);
    for (const array of values) {
      assert.ok(Array.isArray(array),path);
      assert.deepEqual(Array.from(array),premise,path);
    }
    assert.equal(comparison.result,undefined,path);
    // The .then handlers pass an actual argument, unlike asyncTest.
    assert.deepEqual([...done.args],[undefined],path);
    assert.equal(done.result,undefined,path);
    // The async checkpoint has already run. Observe the ignored outer
    // promise after the original reactions, with a bounded pending test.
    const outcome = [];
    const read = inspect(ctx,"(p,note) => {p.then(v => note(true,v), e => note(false,e));}");
    read(result,(ok,value) => { outcome.push([ok,value]); });
    inspect(ctx,"void 0");
    assert.deepEqual(outcome,[[true,undefined]],path);
    assert.equal(events.length,2,path);
  };
}
