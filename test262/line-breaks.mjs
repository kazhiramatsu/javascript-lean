import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/comments/S7.4_A1_T2.js",{"sha256":"9bda63a58b8c8331d804db7b5a230c9bbc9c7666e80024d7045b36c48f9072f8","kind":"trivia","probes":0,"profile":"lineBreaks"}],
  ["test/language/comments/S7.4_A4_T2.js",{"sha256":"e41c7bf3caaa06b740b310335109a8aaa247b2db461b6496a88ef370af9d37eb","kind":"trivia","probes":0,"profile":"lineBreaks"}],
  ["test/language/comments/S7.4_A4_T3.js",{"sha256":"586d8fa734617d4bab771866246b5f22cab19d78db739e6b477ffb5402572684","kind":"trivia","probes":0,"profile":"lineBreaks"}],
  ["test/language/comments/S7.4_A4_T5.js",{"sha256":"ddd34b276bac5cebbe7e65916e13e2c4202476e72eabb3df2304861bca103025","kind":"trivia","probes":0,"profile":"lineBreaks"}],
  ["test/language/comments/S7.4_A4_T6.js",{"sha256":"a39a05d647b80b3c5965e04214fa787940b0c7a34fe2f3e81455f715c6b96d40","kind":"trivia","probes":0,"profile":"lineBreaks"}],
  ["test/language/comments/S7.4_A4_T7.js",{"sha256":"ed0124abde72280710426f77321b889a2329a4ec1c5f19dc9959874a6e1597ab","kind":"trivia","probes":0,"profile":"lineBreaks"}],
  ["test/language/comments/mongolian-vowel-separator-multi.js",{"sha256":"55795a2ce200a8cfd0c03cb6236a69cdabe216c08ec8e57027e0d4602be25d81","kind":"numbers","probes":1,"profile":"lineBreaks"}],
  ["test/language/comments/mongolian-vowel-separator-single.js",{"sha256":"80ef24c0135feac43b2ef8a27c5551edc1bb596530ed6153ac57f1fe3977c7d6","kind":"numbers","probes":1,"profile":"lineBreaks"}],
  ["test/language/comments/multi-line-asi-carriage-return.js",{"sha256":"017f4b96f995d9b3932b604d03ba1f25c8fb2a46b4d589c785c5fd3a036accfe","kind":"asi","probes":0,"profile":"lineBreaks"}],
  ["test/language/comments/multi-line-asi-line-feed.js",{"sha256":"17eea7c0ab774857b8aa30e5107dc9b78586309409cff38a709d1bad8e55c9b8","kind":"asi","probes":0,"profile":"lineBreaks"}],
  ["test/language/comments/multi-line-asi-line-separator.js",{"sha256":"d0791542eae76cb6418a10cae0492089655c3a00dcc1f80db0d8a7002d8f902a","kind":"asi","probes":0,"profile":"lineBreaks"}],
  ["test/language/comments/multi-line-asi-paragraph-separator.js",{"sha256":"a1dcc8491403651bc312945dccf64f99c932fc10e4c4fd8f32a3e65acdb3ea32","kind":"asi","probes":0,"profile":"lineBreaks"}],
  ["test/language/line-terminators/7.3-15.js",{"sha256":"ae56e77f43b13a1285bb8c0829d3efcf00a17b8259276562d43d05bd76e84c17","kind":"prop","probes":3,"profile":"lineBreaks","unit":65535}],
  ["test/language/line-terminators/7.3-5.js",{"sha256":"30204fd4aaf7b53e7f9664a7b96682633f29a6fc8228f84dd018374d349e5484","kind":"prop","probes":3,"profile":"lineBreaks","unit":8232}],
  ["test/language/line-terminators/7.3-6.js",{"sha256":"51773eef154ba229c821c1ed47cec77bce2269d1ea97cb3f248a4b428467bf0c","kind":"prop","probes":3,"profile":"lineBreaks","unit":8233}],
]);

function monitor(ctx,row,mode,spec) {
  const { path } = row;
  const { kind,unit } = spec;
  const before = new Set(Reflect.ownKeys(ctx));
  const noError = noFailure(ctx,path);
  const expected = [];
  const globals = new Map();
  if (kind==="numbers") expected.push(["sameValue",0,0]);
  if (kind==="prop") {
    assert.equal("prop" in ctx,false,path);
    const ch = String.fromCharCode(unit);
    if (unit === 65535) {
      const value = "a"+ch+"a";
      globals.set("prop",value);
      expected.push(["sameValue",3,3,"prop.length"],["notSameValue",value,"aa","prop"],
        ["sameValue",ch,ch,"prop[1]"]);
    } else {
      const value = "66"+ch+"123";
      globals.set("prop",value);
      expected.push(["sameValue",value,value,"prop"],["sameValue",ch,ch,"prop[2]"],
        ["sameValue",6,6,"prop.length"]);
    }
  }
  assert.equal(expected.length,spec.probes,path);
  let seen = 0;
  for (const name of ["sameValue","notSameValue"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{
      apply(target,self,args) {
        assert.deepEqual([name,...args],expected[seen++],path);
        const value = Reflect.apply(target,self,args);
        assert.equal(value,undefined,path);
        return value;
      },
    });
  }
  return result => {
    noError();
    assert.equal(seen,expected.length,path);
    const want = kind==="asi" ? "" :
      kind==="trivia" && mode==="strict" ? "use strict" : undefined;
    assert.equal(result,want,path);
    const additions = Reflect.ownKeys(ctx).filter(k=>!before.has(k));
    assert.deepEqual(additions,[...globals.keys()],path);
    bindings(ctx,path,["prop"],globals);
  };
}
export const lineBreaks = makeObserver(cases,monitor);
