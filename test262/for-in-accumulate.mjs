import assert from "node:assert/strict";
import { Script } from "node:vm";

const cases = new Map([
  ["test/language/statements/for-in/S12.6.4_A5.1.js",{"sha256":"fbb226bc816d03721b5350d0691534b59e7e6c3c2cf09b3f656805d024f2d45b","kind":"nested","probes":16}],
  ["test/language/statements/for-in/S12.6.4_A5.js",{"sha256":"c1dcaa2676765b8662f441098cfb60ae7f10bdefc8e22dc8ecb1b19d552f9fea","kind":"nested","probes":16}],
  ["test/language/statements/for-in/S12.6.4_A6.1.js",{"sha256":"6a676a0a209a85f5afc2efce98bafb01de8a5c5fa051018bbadfdfd0eb86763d","kind":"inherited","probes":4}],
  ["test/language/statements/for-in/S12.6.4_A6.js",{"sha256":"77960259a11b4246d7d4fb27c7cef2224b1393aafd3e7bf52bdc2ff8d6226dec","kind":"inherited","probes":4}],
  ["test/language/statements/for-in/S12.6.4_A7_T1.js",{"sha256":"b3e4ba60246c3baec33bfd95689572f26621473dbda3dde328a3d69645f7791b","kind":"erase","probes":8}],
  ["test/language/statements/for-in/S12.6.4_A7_T2.js",{"sha256":"7d80710088062a4fc2549e070ef191845b643b6dab940468231d59065381b750","kind":"nullHolder","probes":6}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorForInAccumulate,
};

function inspect(ctx,src) {
  return new Script(src,{ filename:"loop-inspection.js" }).runInContext(ctx,{ timeout:1000 });
}

function expected(kind) {
  if (kind === "nested") {
    const keys = ["a","b","c","d"];
    const parts = keys.flatMap(x => keys.map((y,i) => x + y + (i+1)));
    const text = parts.join("");
    return { text, queries: parts.map((q,i) => [text,q,i*3]) };
  }
  if (kind === "inherited") {
    const text = "prop1hinthintedfeat2";
    const args = ["prop1","feat2","hinthinted","hintprotohint"];
    return { text, queries: args.map(q => [text,q,text.indexOf(q)]) };
  }
  const text = "aa1ca3";
  const queries = [["aa","b",-1],["ba","b",0],["ca","b",-1],["aa","b",-1],["ca","b",-1]];
  if (kind === "erase") queries.push([text,"aa1",0],[text,"ca3",3],[text,"ba2",-1]);
  return { text, queries };
}

function monitorForInAccumulate(ctx,row,mode,spec) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const { kind,probes } = spec;
  const { text, queries } = expected(kind);
  const deletion = kind === "erase" || kind === "nullHolder";
  let seen = 0, failures = 0, assertions = 0;
  ctx.Test262Error = new Proxy(ctx.Test262Error,{
    construct(fn,args,newTarget) {
      failures++;
      return Reflect.construct(fn,args,newTarget);
    }
  });
  const proto = inspect(ctx,"String.prototype");
  proto.indexOf = new Proxy(proto.indexOf,{
    apply(fn,receiver,args) {
      const result = Reflect.apply(fn,receiver,args);
      assert.ok(seen < queries.length,path);
      const [subject,q,index] = queries[seen];
      assert.equal(receiver,subject,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],q,path);
      assert.equal(result,index,path);
      if (deletion && seen < 5) {
        assert.equal(ctx.__key,seen < 3 ? "aa" : "ca",path);
        assert.equal(ctx.__accum,seen < 3 ? "" : "aa1",path);
        assert.equal(Object.hasOwn(ctx.__obj,"ba"),seen < 2,path);
      }
      seen++;
      return result;
    }
  });
  if (kind === "nullHolder") {
    ctx.assert = new Proxy(ctx.assert,{
      apply(fn,receiver,args) {
        const result = Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        assert.equal(seen,5,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],true,path);
        assert.equal(args[1],"Unexpected value: 'aa1ca3'",path);
        assertions++;
        return result;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(failures,0,path);
    assert.equal(seen,queries.length,path);
    assert.equal(seen + assertions,probes,path);
    if (kind === "nested") {
      assert.equal(ctx.__arr,text,path);
      assert.equal(ctx.__key,"d",path);
      assert.equal(ctx.__ind,"dd",path);
      assert.deepEqual(Object.keys(ctx.__hash__map),["a","b","c","d"],path);
      for (const inner of Object.values(ctx.__hash__map)) {
        assert.deepEqual(Object.values(inner),[1,2,3,4],path);
      }
    } else if (kind === "inherited") {
      assert.equal(ctx.__accum,text,path);
      assert.equal(ctx.key,"feat",path);
      assert.deepEqual(Object.keys(ctx.__instance),["prop","hint"],path);
      assert.equal(Object.getPrototypeOf(ctx.__instance),ctx.FACTORY.prototype,path);
      assert.equal(ctx.__instance.hint,"hinted",path);
      assert.equal(ctx.FACTORY.prototype.hint,"protohint",path);
      assert.equal(ctx.__instance.feat,2,path);
    } else {
      assert.equal(ctx.__accum,text,path);
      assert.equal(ctx.__key,"ca",path);
      assert.deepEqual(Object.keys(ctx.__obj),["aa","ca"],path);
      assert.deepEqual(Object.values(ctx.__obj),[1,3],path);
      assert.equal(Object.getPrototypeOf(ctx.__obj) === null,kind === "nullHolder",path);
      assert.ok(!Object.hasOwn(ctx,"key"),path);
    }
  };
}
