import assert from "node:assert/strict";
import { Script } from "node:vm";

import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const cases = new Map([
  ["test/language/statements/for/scope-body-lex-boundary-continue-outer.js",{"sha256":"5af93ab1da01f2ac07da071dbcc7c72af4469acee0f7a960735c7dc0f883d4f0","kind":"nested","probes":1}],
  ["test/language/statements/for/scope-body-lex-boundary-continue.js",{"sha256":"083775aa8a2fada2f8058df9a08bb3dbfc4962312f076c069e3123d151754c28","kind":"sequence","probes":6}],
]);

export const observer = {
  paths: [...cases.keys()],
  get: path => cases.get(path),
  monitor: monitorClassicForContinue,
};

const runs = {
  nested:[
    { expected:["0:0","1:0","1:1","2:0","2:1","2:2"] }
  ],
  sequence:[
    { expected:[0,1,2], message:"unlabelled continue" },
    { expected:[0,1,2], message:"labelled continue" },
    { expected:[1,2], atPush:[0,1], message:"binding updated in the body before continue" },
    { expected:[0,"f0",1,"f1",2,"f2"], message:"continue in try with finally" },
    { expected:[0,2], message:"conditional continue: skip probe" },
    { expected:[0,1,2,3], message:"conditional continue: always probe" }
  ]
};

function array(values,expected,path) {
  assert.ok(Array.isArray(values),path);
  assert.equal(values.length,expected.length,path);
  for (let i=0;i<expected.length;i++) {
    assert.ok(Object.hasOwn(values,i),path);
    assert.equal(values[i],expected[i],path);
  }
}

function trace(source,path,mode,steps) {
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  new Script("const assert={compareArray(a,b){if(a.length!==b.length)throw Error();for(let i=0;i<a.length;i++)if(!Object.is(a[i],b[i]))throw Error();}};")
    .runInContext(ctx,{timeout:1000});
  const appended = [];
  ctx.Array.prototype.push = new Proxy(ctx.Array.prototype.push,{
    apply(fn,receiver,args) {
      assert.equal(receiver,ctx.probes,path);
      assert.equal(args.length,1,path);
      const f = args[0];
      assert.equal(typeof f,"function",path);
      const early = f();
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,receiver.length,path);
      assert.equal(receiver[result-1],f,path);
      appended.push({ f, early });
      return result;
    }
  });
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const result = new Script(code,{filename:path}).runInContext(ctx,{timeout:1000});
  assert.equal(result,undefined,path);
  const early = steps.flatMap(s => s.atPush || s.expected);
  const late = steps.flatMap(s => s.expected);
  assert.equal(appended.length,early.length,path);
  for (let i=0;i<appended.length;i++) {
    assert.equal(appended[i].early,early[i],path);
    assert.equal(appended[i].f(),late[i],path);
  }
}

function monitorClassicForContinue(ctx,row,mode,spec,source) {
  const { path } = row;
  assert.equal(cases.get(path),spec,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.ok(mode === "strict" || mode === "sloppy",path);
  const steps = runs[spec.kind];
  assert.equal(steps.length,spec.probes,path);
  const arrays = new Set(), retained = new Map();
  let seen = 0;
  ctx.assert.compareArray = new Proxy(ctx.assert.compareArray,{
    apply(fn,receiver,args) {
      assert.ok(seen < spec.probes,path);
      const { expected,message } = steps[seen];
      assert.equal(args.length,message === undefined ? 2 : 3,path);
      assert.equal(args[2],message,path);
      assert.notEqual(args[0],args[1],path);
      assert.notEqual(args[0],ctx.probes,path);
      array(args[0],expected,path);
      array(args[1],expected,path);
      assert.ok(Array.isArray(ctx.probes),path);
      assert.ok(!arrays.has(ctx.probes),path);
      arrays.add(ctx.probes);
      assert.equal(ctx.probes.length,expected.length,path);
      for (let i=0;i<expected.length;i++) {
        const f = ctx.probes[i];
        assert.equal(typeof f,"function",path);
        assert.ok(!retained.has(f),path);
        retained.set(f,expected[i]);
      }
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      seen++;
      return result;
    }
  });
  return completion => {
    assert.equal(completion,undefined,path);
    assert.equal(seen,spec.probes,path);
    for (const [f,v] of retained) assert.equal(f(),v,path);
    assert.ok(!("i" in ctx) && !("j" in ctx),path);
    trace(source,path,mode,steps);
  };
}
