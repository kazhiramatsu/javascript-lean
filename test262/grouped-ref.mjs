import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { makeObserver, bindings, instrument, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/grouping/S11.1.6_A2_T1.js",{"sha256":"5b3fac2c2150d1eaef0b8fb46e01fee6b07538d22e741535f3cad26eea6dfe9b","kind":"both","probes":3,"profile":"groupedRef"}],
  ["test/language/expressions/grouping/S11.1.6_A2_T2.js",{"sha256":"9cb5d30ba37ecbfe69e5a9b1bda46354afca22a94556eec06e2ba706b8fe0014","kind":"name","probes":1,"profile":"groupedRefSloppy"}],
  ["test/language/expressions/grouping/S11.1.6_A3_T6.js",{"sha256":"f569f39153f49d7032bd2d004215b4acc02a2ef6a1effbaab8da1ed7d41518f0","kind":"name","probes":1,"profile":"groupedRefSloppy"}],
]);

function absent(ctx,path) {
  assert.equal("x" in ctx,false,path);
  assert.equal("object" in ctx,false,path);
}

function objectBinding(ctx,path) {
  const o = ctx.object;
  bindings(ctx,path,["object"],new Map([["object",o]]));
  assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
  assert.equal(Reflect.ownKeys(o).length,0,path);
  assert.equal("x" in ctx,false,path);
}

// Only the final typeof reads the inherited property. Deletion of
// the absent own property must leave this getter and receiver intact.
function checkProperty(row,mode,spec,source) {
  const {path} = row;
  let proto;
  try {
    instrument(row,mode,spec,source,ctx=>{
      absent(ctx,path);
      proto = ctx.Object.prototype;
      assert.equal("prop" in proto,false,path);
      let reads = 0;
      function getter() {
        assert.equal(this,ctx.object,path);
        reads++;
        return undefined;
      }
      Object.defineProperty(proto,"prop",{configurable:true,get:getter});
      return result=>{
        assert.equal(result,undefined,path);
        objectBinding(ctx,path);
        assert.equal(reads,1,path);
        assert.equal(Object.getOwnPropertyDescriptor(proto,"prop").get,getter,path);
      };
    });
  } finally {
    if (proto) assert.ok(Reflect.deleteProperty(proto,"prop"),path);
  }
}

// The negative control uses a separate ordinary global with a locked
// accessor. A premature GetValue would touch it and miss the false result.
function checkName(row,mode,spec,source) {
  const {path} = row;
  assert.equal(mode,"sloppy",path);
  assert.equal(sha256(source),spec.sha256,path);
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  const Failure = new Script("class Test262Error extends Error {}\nTest262Error")
    .runInContext(ctx,{timeout:1000});
  absent(ctx,path);
  let reads = 0;
  function getter() { reads++; return 1; }
  Object.defineProperty(ctx,"x",{configurable:false,get:getter});
  const script = new Script(source,{filename:path});
  assert.throws(()=>script.runInContext(ctx,{timeout:1000}),err=>
    err.constructor === Failure && err.message === "#1: delete (x) === true",path);
  assert.equal(reads,0,path);
  const d = Object.getOwnPropertyDescriptor(ctx,"x");
  assert.equal(d.get,getter,path);
  assert.equal(d.configurable,false,path);
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  absent(ctx,path);
  const clean = noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    clean();
    if (spec.kind === "both") {
      objectBinding(ctx,path);
      assert.equal("prop" in ctx.object,false,path);
      checkProperty(row,mode,spec,source);
    } else {
      absent(ctx,path);
      checkName(row,mode,spec,source);
    }
  };
}

const select = name=>makeObserver(new Map([...cases].filter(([,s])=>s.profile === name)),monitor);
export const groupedRef = select("groupedRef");
export const groupedRefSloppy = select("groupedRefSloppy");
