import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/for/head-init-expr-check-empty-inc-empty-syntax.js",{"sha256":"5f5ffdcffbe60eaf975fa0a90fc87f684553ed8b78c2bbd37b41a2fd7b0939ae","profile":"classicForEmpty","kind":"expression","probes":0}],
  ["test/language/statements/for/head-init-var-check-empty-inc-empty-syntax.js",{"sha256":"b0961c5b0537b707dab22469c7257fc202b1845fa3cc32f8346030d336c287d8","profile":"classicForEmpty","kind":"var","probes":0}],
  ["test/language/statements/for/head-init-expr-check-empty-inc-empty-completion.js",{"sha256":"a02585fe16e2717fb6c72261a4ba04d5255239470e6923b0b6dc2ee55acbaef0","profile":"classicForEval","kind":"expression","probes":1}],
  ["test/language/statements/for/head-init-var-check-empty-inc-empty-completion.js",{"sha256":"f00675d5b4e46d9b3207d044f5d891ba8e4648c6de5f87d9c644da51509a2a7d","profile":"classicForEval","kind":"var","probes":1}],
]);

function observer(profile) {
  return {
    paths: [...cases].filter(([,spec]) => spec.profile === profile).map(([path]) => path),
    get: path => cases.get(path)?.profile === profile ? cases.get(path) : undefined,
    monitor: monitorClassicForEmpty,
  };
}

export const classicForEmpty = observer("classicForEmpty");
export const classicForEval = observer("classicForEval");

export function permitsEval(row) {
  const spec = cases.get(row.path);
  return Boolean(spec && spec.profile === "classicForEval" && spec.sha256 === row.sha256);
}

function property(ctx,name,value,configurable,path) {
  const d = Object.getOwnPropertyDescriptor(ctx,name);
  assert.ok(d,path);
  assert.equal(d.value,value,path);
  assert.equal(d.writable,true,path);
  assert.equal(d.enumerable,true,path);
  assert.equal(d.configurable,configurable,path);
}

function trace(source,row,mode,hidden) {
  const { path } = row;
  const ctx = scriptContext({ codeGeneration:{ strings:permitsEval(row),wasm:false } });
  new Script("const assert={sameValue(x,y){if(!Object.is(x,y))throw Error();}};")
    .runInContext(ctx,{ timeout:1000 });
  let reads = 0, assigned = 0, stores = 0;
  Object.defineProperty(ctx,"supreme",{
    enumerable:true,configurable:true,
    get() {
      assert.equal(assigned,1,path);
      assert.equal(stores,hidden ? 0 : reads+1,path);
      reads++;
      return 5;
    },
    set(value) {
      assert.equal(value,5,path);
      assigned++;
    }
  });
  Object.defineProperty(ctx,"count",{
    enumerable:true,configurable:true,
    get() {
      assert.ok(!hidden,path);
      return stores-1;
    },
    set(value) {
      assert.ok(!hidden,path);
      assert.equal(value,stores,path);
      assert.equal(stores,reads,path);
      stores++;
    }
  });
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{ filename:path }).runInContext(ctx,{ timeout:1000 });
  assert.equal(result,undefined,path);
  assert.equal(assigned,1,path);
  assert.equal(reads,6,path);
  assert.equal(stores,hidden ? 0 : 6,path);
}

function monitorClassicForEmpty(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.ok(mode === "sloppy" || mode === "strict",path);
  const nested = spec.profile === "classicForEval";
  assert.equal(permitsEval(row),nested,path);
  const declares = nested && spec.kind === "var";
  const hidden = declares && mode === "strict";
  for (const name of ["supreme","count","__evaluated"]) assert.ok(!(name in ctx),path);
  let probes = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(probes < spec.probes,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],undefined,path);
      assert.equal(args[1],undefined,path);
      assert.equal(args[2],"#1: __evaluated === 4. Actual:  __evaluated ===undefined",path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      probes++;
      return result;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(probes,spec.probes,path);
    property(ctx,"supreme",5,false,path);
    if (nested) property(ctx,"__evaluated",undefined,false,path);
    else assert.ok(!("__evaluated" in ctx),path);
    if (hidden) assert.ok(!("count" in ctx),path);
    else property(ctx,"count",5,declares,path);
    trace(source,row,mode,hidden);
  };
}
