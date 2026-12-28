import assert from "node:assert/strict";
import { Script } from "node:vm";
import { inspectAsync } from "./iterator-inspection.mjs";
import { fromAsyncRoot as root, pinnedAsync } from "./iterator-async-metadata.mjs";

const plans = new Map([
  ["thisarg-object.js",{sha256:"f623ad9148c1ee663ebebde9ba6a26e1715c8eae1ae60725698238acf170f823",
    kind:"object"}],
  ["thisarg-omitted-sloppy.js",{sha256:"8ab8f02850a3c73156be3987fa3bd181bbcc719c4470d1a436e68a1e827c4566",
    kind:"omitted",mode:"sloppy"}],
  ["thisarg-primitive-sloppy.js",{sha256:"2caa213c18ad34fbfd740327bbe349752ea855d26c8a62192c91b864ce9e1dff",
    kind:"primitive",mode:"sloppy"}],
  ["thisarg-omitted-strict.js",{sha256:"33b427ef39b9fbccb1f63b90db1e0dcf06e9bfe09b6d98698e246f74f29ad4e9",
    kind:"omitted",mode:"strict"}],
  ["thisarg-primitive-strict.js",{sha256:"bb7276a2f362d2538ca592f4faf5d88e869a01c1c3156433b6157da2b3f7091c",
    kind:"primitive",mode:"strict"}],
]);
function lookup(path) {
  if (path.startsWith(root)) return plans.get(path.slice(root.length));
}
export function receiverProfile(path) {
  const spec = lookup(path);
  if (spec) return spec.mode === "sloppy" ? "asyncIteratorThisSloppy" :
    spec.mode === "strict" ? "asyncIteratorThisStrict" : "asyncIteratorThis";
}
export function receiverMetadata(row,profile,source) {
  const spec = lookup(row.path);
  assert.ok(spec && receiverProfile(row.path) === profile,row.path);
  pinnedAsync(row,source,spec.sha256,["asyncHelpers.js"],["Array.fromAsync"],spec.mode);
}

const realm = new Script(`({globalThis,
  string:String.prototype, number:Number.prototype, bigint:BigInt.prototype,
  boolean:Boolean.prototype, symbol:Symbol.prototype
})`);

// Record the raw receiver of each Call and the value of this seen by the
// original function. Binding a primitive in sloppy code creates a fresh
// wrapper in that function's realm on every invocation.
export function monitorReceiver(ctx,path) {
  const spec = lookup(path);
  assert.ok(spec,path);
  const {R,watch,promise,value} = inspectAsync(ctx,path);
  const boxes = realm.runInContext(ctx,{timeout:1000});
  const wrappers = new Set(), replies = [], calls = [], actual = [];
  const values = [undefined,null,"string",3.1416,42n,true];
  const groups = spec.kind === "primitive" ? 7 : 1;
  let reports = 0;
  for (const name of ["sameValue","notSameValue"]) watch(ctx.assert,name,(fn,self,args) => {
    actual.push([name,args[0],args[1]]);
    return Reflect.apply(fn,self,args);
  });
  watch(R.Array,"fromAsync",(fn,self,args) => {
    assert.equal(self,R.Array,path);
    assert.equal(args.length,spec.kind === "omitted" ? 2 : 3,path);
    assert.deepEqual([...args[0]],[1,2,3],path);
    const index = replies.length, raw = args[2];
    if (spec.kind === "object") assert.equal(Object.getPrototypeOf(raw),R.Object.prototype,path);
    else if (index === 6) {
      assert.equal(typeof raw,"symbol",path);
      assert.equal(raw.description,"symbol",path);
    } else assert.equal(raw,values[index],path);
    args[1] = new Proxy(args[1],{
      apply(mapper,receiver,params) {
        assert.equal(receiver,raw,path);
        const i = calls.length - 3*index;
        assert.ok(i >= 0 && i < 3,path);
        assert.deepEqual([...params],[i+1,i],path);
        const reply = promise(Reflect.apply(mapper,receiver,params));
        calls.push(reply);
        if (spec.mode === "sloppy" && raw != null) {
          const used = actual[0]?.[1];
          const proto = boxes[typeof raw];
          assert.equal(Object.getPrototypeOf(used),proto,path);
          assert.equal(proto.valueOf.call(used),raw,path);
          assert.ok(!wrappers.has(used),path);
          wrappers.add(used);
          assert.deepEqual(actual,[
            ["notSameValue",used,raw],["sameValue","object","object"],["sameValue",raw,raw],
          ],path);
        } else {
          const seen = spec.mode === "sloppy" ? boxes.globalThis : raw;
          assert.equal(actual[0]?.[1],seen,path);
          assert.equal(actual[0]?.[2],seen,path);
          assert.deepEqual(actual,[["sameValue",seen,seen]],path);
        }
        actual.length = 0;
        return reply;
      }
    });
    const reply = promise(Reflect.apply(fn,self,args));
    replies.push(reply);
    return reply;
  });
  watch(ctx,"$DONE",(fn,self,args) => {
    assert.equal(args.length,0,path);
    reports++;
    return Reflect.apply(fn,self,args);
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(reports,1,path);
    assert.equal(replies.length,groups,path);
    assert.equal(calls.length,groups*3,path);
    assert.equal(wrappers.size,spec.mode === "sloppy" && groups === 7 ? 15 : 0,path);
    assert.equal(new Set([...replies,...calls]).size,groups*4,path);
    assert.equal(actual.length,0,path);
    for (const p of calls) assert.equal(value(p),undefined,path);
    for (const p of replies) {
      const output = value(p);
      assert.equal(Object.getPrototypeOf(output),R.Array.prototype,path);
      assert.deepEqual(Object.keys(output),["0","1","2"],path);
      assert.deepEqual([...output],[undefined,undefined,undefined],path);
    }
  };
}
