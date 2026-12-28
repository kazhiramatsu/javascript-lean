import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/for/head-lhs-let.js",{"sha256":"8b86eddac198ea57fff2829f34d2ded2a772fb81aa1210794fd4e73f85e8e5cf","kind":"reference","probes":3}],
  ["test/language/statements/for/let-block-with-newline.js",{"sha256":"73a6d383c765037a38a03a941aa71edd2e05b5893d6361d6b882bdc1093f8cd5","kind":"empty","probes":0}],
  ["test/language/statements/for/let-identifier-with-newline.js",{"sha256":"33188cc83a8a85bd6b82c514ef425aee1123d0b4f18fe452ee7a37c455560b79","kind":"assign","probes":0}],
  ["test/language/statements/while/let-block-with-newline.js",{"sha256":"e65c73b49c344d23aab9d78d1a4ad7fec51e58b1d917df6826e8eec9a76c8bb6","kind":"empty","probes":0}],
  ["test/language/statements/while/let-identifier-with-newline.js",{"sha256":"a05f826e052ed2145102fc97bddeeda7b10479036dc6bdec79769cd6161ac371","kind":"assign","probes":0}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorClassicForLet,
};

function trace(source,path,kind) {
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  new Script("const assert={sameValue(a,b){if(!Object.is(a,b))throw Error();}};")
    .runInContext(ctx,{timeout:1000});
  const operations = kind === "reference" ?
    ["put1","get1","get1","put2","put3","get3","put4","get4","get4"] : [];
  let value, count = 0;
  Object.defineProperty(ctx,"let",{
    enumerable:true,configurable:true,
    get() {
      assert.equal(operations[count++],"get"+value,path);
      return value;
    },
    set(v) {
      assert.equal(operations[count++],"put"+v,path);
      value = v;
    }
  });
  const result = new Script(source,{filename:path}).runInContext(ctx,{timeout:1000});
  assert.equal(result,kind === "assign" ? 1 : undefined,path);
  assert.equal(count,operations.length,path);
}

function monitorClassicForLet(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.equal(mode,"sloppy",path);
  assert.ok(!("let" in ctx) && !("x" in ctx),path);
  const probes = [[1,"IdentifierReference"],[3,"AssignmentExpression"],[4,"MemberExpression"]];
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(seen < spec.probes,path);
      const [value,message] = probes[seen];
      assert.equal(args.length,3,path);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      assert.equal(args[2],message,path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      seen++;
      return result;
    }
  });
  return completion => {
    assert.equal(seen,spec.probes,path);
    assert.equal(completion,spec.kind === "assign" ? 1 : undefined,path);
    for (const [name,kind,value,configurable] of [
      ["let","reference",4,false],["x","assign",1,true]
    ]) {
      const d = Object.getOwnPropertyDescriptor(ctx,name);
      assert.equal(Boolean(d),spec.kind === kind,path);
      if (d) {
        assert.equal(d.value,value,path);
        assert.equal(d.configurable,configurable,path);
        assert.equal(d.enumerable,true,path);
        assert.equal(d.writable,true,path);
      }
    }
    trace(source,path,spec.kind);
  };
}
