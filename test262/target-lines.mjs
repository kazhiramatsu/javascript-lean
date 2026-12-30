import assert from "node:assert/strict";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/new.target/asi.js",{"sha256":"772c8f341b1e2f259cc51d1049f1b1db6cc73f0767b9f57a379e0405550905c9","kind":"pairs","probes":8,"profile":"targetLines"}],
]);


const names = ["withSpaces","withLineBreaks","withSLDC","withMLC"];
const messages = [
  "tokens seperated by whitespace","tokens separateed by whitespace",
  "tokens seperated by line breaks","tokens seperated by line breaks",
  "tokens separated by SingleLineDelimitedComments","tokens separated by SingleLineDelimitedComments",
  "tokens separated by MultiLineComments","tokens separated by MultiLineComments"
];

function monitor(ctx,{path},_mode,{probes}) {
  const proto = ctx.Function.prototype;
  const noError = noFailure(ctx,path);
  const declared = ["newTarget",...names];
  const values = new Map(declared.map(k=>[k,undefined]));
  for (const name of declared) assert.equal(name in ctx,false,path);
  const fresh = new Set(Reflect.ownKeys(ctx));
  const functions = new Set();
  const prototypes = new Set();
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(seen < probes,path);
      const name = names[Math.floor(seen/2)];
      const f = ctx[name];
      if (seen%2 === 0) {
        assert.equal(typeof f,"function",path);
        assert.equal(Object.getPrototypeOf(f),proto,path);
        assert.equal(f.name,name,path);
        assert.equal(f.length,0,path);
        assert.equal(f.prototype.constructor,f,path);
        assert.equal(functions.has(f),false,path);
        assert.equal(prototypes.has(f.prototype),false,path);
        functions.add(f);
        prototypes.add(f.prototype);
        values.set(name,f);
      } else {
        assert.equal(f,values.get(name),path);
      }
      const expected = seen%2 ? f : undefined;
      values.set("newTarget",expected);
      bindings(ctx,path,declared,values);
      assert.equal(args.length,3,path);
      assert.equal(args[0],expected,path);
      assert.equal(args[1],expected,path);
      assert.equal(args[2],messages[seen],path);
      seen++;
      return Reflect.apply(fn,receiver,args);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    noError();
    assert.equal(seen,8,path);
    assert.equal(functions.size,4,path);
    assert.equal(prototypes.size,4,path);
    assert.equal(Reflect.ownKeys(ctx).filter(k=>!fresh.has(k)).length,5,path);
    bindings(ctx,path,declared,values);
  };
}

export const targetLines = makeObserver(cases,monitor);
