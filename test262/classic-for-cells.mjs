import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/for/scope-body-lex-boundary.js",{"sha256":"8a6530c5aeabba74c8353206a89fe9e1a6d780d26f3cdaa877027c7c354e6ba0","kind":"boundary","probes":2}],
  ["test/language/statements/for/scope-body-lex-open.js",{"sha256":"f7b37a157ff93e19ffeb36f2437f3b40cd06406e86eaaf335bb68495d4c6fdee","kind":"change","probes":4}],
  ["test/language/statements/for/scope-head-lex-close.js",{"sha256":"33c69665c6e591c21b45a6095d266899814c4bf990b7ab2ce4400ffdc8736eb9","kind":"closing","probes":4}],
  ["test/language/statements/for/scope-head-lex-open.js",{"sha256":"568873402df5446c4e49954eb9b0f96648e022f614e3af6d7aeef034b90bca4a","kind":"opening","probes":5}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorClassicForCells,
};

function plan(kind) {
  const decl = ["inside","reference from LexicalDeclaration"];
  const test = ["inside",'reference from "test" position'];
  const body = ["inside","reference from statement body"];
  const update = ["inside",'reference from "increment" position'];
  switch (kind) {
    case "boundary": return {
      calls:[["first"],["second"]],
      stores:[["Second",null],["First","first"],["Second","second"]]
    };
    case "change": return {
      calls:[["outside"],test,body,update],
      stores:[["Before","outside"],["Test","inside"],["Body","inside"],["Incr","inside"]]
    };
    case "closing": return {
      calls:[body,update,test,["outside"]],
      stores:[["Test","inside"],["Body","inside"],["Incr","inside"],["Test","inside"]]
    };
    case "opening": return {
      calls:[["outside"],decl,test,body,update],
      stores:[["Before","outside"],["Decl","inside"],["Test","inside"],["Body","inside"],["Incr","inside"]]
    };
    default: throw new Error("unexpected binding profile");
  }
}

function inspect(ctx,kind,path) {
  assert.ok(!Object.hasOwn(ctx,"x"),path);
  assert.ok(!Object.hasOwn(ctx,"_"),path);
  const restored = new Script("typeof x === 'undefined' ? undefined : x").runInContext(ctx,{timeout:1000});
  assert.equal(restored,kind === "closing" || kind === "opening" ? "outside" : undefined,path);
  if (kind !== "boundary") assert.equal(ctx.run,false,path);
}

function checkClosures(ctx,expected,path) {
  for (const [suffix,result] of expected) {
    if (result === null) continue;
    const fn = ctx["probe"+suffix];
    assert.equal(typeof fn,"function",path);
    assert.equal(fn(),result,path);
  }
}

function trace(source,path,mode,kind,stores) {
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  new Script("const assert={sameValue(x,y){if(!Object.is(x,y))throw Error();}};")
    .runInContext(ctx,{timeout:1000});
  let count = 0;
  const retired = new Map();
  for (const suffix of new Set(stores.map(([suffix]) => suffix))) {
    let value;
    Object.defineProperty(ctx,"probe"+suffix,{
      configurable:true,enumerable:true,
      get() { return value; },
      set(next) {
        assert.ok(count < stores.length,path);
        const [where,expected] = stores[count++];
        assert.equal(suffix,where,path);
        if (expected === null) assert.equal(next,null,path);
        else {
          assert.equal(typeof next,"function",path);
          assert.ok(!retired.has(next),path);
          assert.equal(next(),expected,path);
          retired.set(next,expected);
        }
        value = next;
      }
    });
  }
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{filename:path}).runInContext(ctx,{timeout:1000});
  assert.equal(result,undefined,path);
  assert.equal(count,stores.length,path);
  for (const [fn,expected] of retired) assert.equal(fn(),expected,path);
  inspect(ctx,kind,path);
}

function monitorClassicForCells(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  const { calls,stores } = plan(spec.kind);
  assert.equal(calls.length,spec.probes,path);
  let probes = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(probes < calls.length,path);
      const [value,message] = calls[probes];
      assert.equal(args.length,message === undefined ? 2 : 3,path);
      assert.equal(args[0],value,path);
      assert.equal(args[1],value,path);
      assert.equal(args[2],message,path);
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      probes++;
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(probes,spec.probes,path);
    inspect(ctx,spec.kind,path);
    checkClosures(ctx,stores,path);
    trace(source,path,mode,spec.kind,stores);
  };
}
