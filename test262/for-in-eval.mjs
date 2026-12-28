import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-in/S12.6.4_A3.1.js",{"sha256":"9dc1d6884305ed269cbdbc95f8af34531b28ace5b76456af65415425c0802298","kind":"array","declares":true,"probes":4}],
  ["test/language/statements/for-in/S12.6.4_A3.js",{"sha256":"42ae0699f17bfce9d79605bc636d7ccc14c1bce8b17b2f007cd73514e8c7d5c3","kind":"array","declares":false,"probes":4}],
  ["test/language/statements/for-in/S12.6.4_A4.1.js",{"sha256":"0160b5c165dac9ddc3ee81d33310b873bea445055c72df5939dd163ceeb3479c","kind":"hash","declares":true,"probes":4}],
  ["test/language/statements/for-in/S12.6.4_A4.js",{"sha256":"9d55447437d7ca96fbf1af2957ef02d49d1774710e9ac172592c76246a0ccfe9","kind":"hash","declares":false,"probes":4}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForInEval,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"loop-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

// Use only after authenticating the full outer Script and the required
// harness in the loop driver. Replacing eval breaks direct evaluation.
export function permitsEval(row) {
  const spec = cases.get(row.path);
  return Boolean(spec && spec.sha256 === row.sha256);
}

function monitorForInEval(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(permitsEval(row),path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const array = spec.kind === "array";
  const text = array ? "2143" : "abcd";
  const last = array ? "3" : "4";
  const visible = mode === "sloppy" || !spec.declares;
  assert.ok(!inspect(ctx,"'ind' in globalThis"),path);
  const proto = inspect(ctx,"String.prototype");
  let probes = 0, failures = 0;
  ctx.Test262Error = new Proxy(ctx.Test262Error,{
    construct(fn,args,newTarget) {
      failures++;
      return Reflect.construct(fn,args,newTarget);
    }
  });
  proto.indexOf = new Proxy(proto.indexOf,{
    apply(fn,receiver,args) {
      const result = Reflect.apply(fn,receiver,args);
      assert.ok(probes < spec.probes,path);
      assert.equal(ctx.__str,text,path);
      assert.equal(ctx.__evaluated,text,path);
      assert.equal(receiver,text,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],text[probes],path);
      assert.equal(result,probes,path);
      probes++;
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(failures,0,path);
    assert.equal(probes,spec.probes,path);
    assert.equal(ctx.__evaluated,text,path);
    assert.equal(ctx.__str,text,path);
    assert.equal(inspect(ctx,"'ind' in globalThis"),visible,path);
    assert.equal(ctx.ind,visible ? last : undefined,path);
    if (array) {
      assert.ok(Array.isArray(ctx.arr),path);
      assert.deepEqual(Array.from(ctx.arr),[2,1,4,3],path);
      assert.deepEqual(Object.keys(ctx.arr),["0","1","2","3"],path);
    } else {
      assert.deepEqual(Object.keys(ctx.hash),["1","2","3","4"],path);
      assert.deepEqual(Object.values(ctx.hash),["a","b","c","d"],path);
    }
  };
}
