import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/for/head-const-fresh-binding-per-iteration.js",{"sha256":"0275c7a67595fe2f85f12c8cc1b3fb4ea5006bb7b8c20c235d2d2b820d9b33c5","kind":"const","probes":1}],
  ["test/language/statements/for/head-let-destructuring.js",{"sha256":"b9e7746c01683828e7fdd59f7d9706f733ba434d9041ea653bb1ca0f5dd73d42","kind":"pattern","probes":2}],
  ["test/language/statements/for/head-let-fresh-binding-per-iteration.js",{"sha256":"7019d8aba4cc440306d36fb4b4c42d374a97053ac9c38acadb66ba09b53b839a","kind":"let","probes":1}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorClassicForCount,
};

function trace(source,path,mode) {
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  const stats = new Script(
    "const assert={sameValue(a,b){if(!Object.is(a,b))throw Error();}};" +
    "(() => {" +
    " const array = Array.prototype[Symbol.iterator];" +
    " const proto = Object.getPrototypeOf([].values());" +
    " if ('return' in proto) throw Error();" +
    " const next = proto.next;" +
    " let it;" +
    " const log = {opens:0,steps:0,returns:0};" +
    " Array.prototype[Symbol.iterator] = function() {" +
    "   if (this.length!==1 || this[0]!==23 || log.opens++) throw Error();" +
    "   return it=Reflect.apply(array,this,[]);" +
    " };" +
    " proto.next = function() {" +
    "   if (this!==it || log.steps++) throw Error();" +
    "   const result=Reflect.apply(next,it,[]);" +
    "   if (result.done || result.value!==23) throw Error();" +
    "   return result;" +
    " };" +
    " Object.defineProperty(proto,'return',{get() {" +
    "   if (this!==it || log.steps!==1 || log.returns++) throw Error();" +
    "   return undefined;" +
    " }});" +
    " return log;" +
    "})()"
  ).runInContext(ctx,{timeout:1000});
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{filename:path}).runInContext(ctx,{timeout:1000});
  assert.equal(result,undefined,path);
  assert.equal(stats.opens,1,path);
  assert.equal(stats.steps,1,path);
  assert.equal(stats.returns,1,path);
  assert.equal(ctx.value,23,path);
}

function monitorClassicForCount(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  const pattern = spec.kind === "pattern";
  const expected = pattern ? [["undefined","binding is block-scoped"],[23]] :
    [[2,"The value of `s` is `2`"]];
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(seen < spec.probes,path);
      const [value,msg] = expected[seen];
      assert.equal(args.length,msg === undefined ? 2 : 3,path);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      assert.equal(args[2],msg,path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      seen++;
      return result;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(seen,spec.probes,path);
    assert.ok(!("x" in ctx),path);
    const restored = new Script("typeof x").runInContext(ctx,{timeout:1000});
    assert.equal(restored,"undefined",path);
    if (pattern) {
      assert.equal(ctx.value,23,path);
      trace(source,path,mode);
    } else {
      assert.ok(!("s" in ctx) && !("z" in ctx),path);
      const bindings = new Script("[s,z]").runInContext(ctx,{timeout:1000});
      assert.equal(bindings.length,2,path);
      assert.equal(bindings[0],2,path);
      assert.equal(bindings[1],2,path);
    }
  };
}
