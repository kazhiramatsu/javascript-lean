import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/function/name-arguments-non-strict.js",{"sha256":"9878a530009eeced1a3e3dce7d21df3d944011647070c2108aef8a5c89d79247","kind":"namedArguments","probes":0,"profile":"simpleFormal","label":"arguments","arity":0}],
  ["test/language/expressions/function/name-eval-non-strict.js",{"sha256":"6a68330f4f19dae0b29126e970f0dc31fe18e4f47a82c2442e96d09eb6258c29","kind":"namedEval","probes":0,"profile":"simpleFormal","label":"eval","arity":0}],
  ["test/language/expressions/function/param-arguments-non-strict.js",{"sha256":"23799fe0c56c5376c68018b7320b0adb32ef711646e399eebf2ff052882c73d3","kind":"formalArguments","probes":0,"profile":"simpleFormal","label":"foo","arity":1}],
  ["test/language/expressions/function/param-duplicated-non-strict.js",{"sha256":"4429b54fc14344cee4bf7b71fd1c4de5078a94b2f3fe7e3b0e8a2e07d6822d1f","kind":"duplicate","probes":0,"profile":"simpleFormal","label":"foo","arity":2}],
  ["test/language/expressions/function/param-duplicated-trailing-comma-non-strict.js",{"sha256":"6d98bc040c2a02eddc9a41a0b4921a841af364adbb7a6533a5c7679d6bf1dbb7","kind":"trailing","probes":0,"profile":"simpleFormal","label":"","arity":2}],
  ["test/language/expressions/function/param-eval-non-strict-is-correct-value.js",{"sha256":"0aa1569166776c10b1b29553cc6cfd976023e3d77edda8eb9ad299e438ee5ca6","kind":"invoked","probes":2,"profile":"simpleFormal","label":"foo","arity":1}],
  ["test/language/expressions/function/param-eval-non-strict.js",{"sha256":"e459b9093853c1e9f45a5d6f786690ed6f436d8351928ca984df5a2d5746176b","kind":"formalEval","probes":0,"profile":"simpleFormal","label":"foo","arity":1}],
]);


const descriptor = Object.getOwnPropertyDescriptor;
const prototype = Object.getPrototypeOf;

function checkFunction(ctx,fn,spec,path) {
  assert.equal(typeof fn,"function",path);
  assert.equal(prototype(fn),ctx.Function.prototype,path);
  for (const [key,expected,writable,configurable] of [
    ["name",spec.label,false,true],["length",spec.arity,false,true],
    ["prototype",fn.prototype,true,false]
  ]) {
    const d=descriptor(fn,key);
    assert.equal(d.value,expected,path);
    assert.equal(d.writable,writable,path);
    assert.equal(d.configurable,configurable,path);
    assert.equal(d.enumerable,false,path);
  }
  assert.equal(prototype(fn.prototype),ctx.Object.prototype,path);
  const c=descriptor(fn.prototype,"constructor");
  assert.equal(c.value,fn,path);
  assert.deepEqual([c.writable,c.enumerable,c.configurable],[true,false,true],path);
}

function monitor(ctx,{path},mode,spec,source) {
  assert.equal(mode,"sloppy",path);
  const intrinsic=ctx.eval;
  const names=["foo","a","arguments","exprCallCount","evalValue"];
  for (const k of names) assert.equal(Object.hasOwn(ctx,k),false,path);
  // Parse only the strict control. The original source is run by the driver.
  assert.throws(()=>new Script('"use strict";\n'+source),SyntaxError,path);
  const seen=[];
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,base,args) {
      assert.equal(base,ctx.assert,path);
      assert.ok(seen.length<spec.probes,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],args[1],path);
      const out=Reflect.apply(fn,base,args);
      assert.equal(out,undefined,path);
      seen.push(args[0]);
      return out;
    }
  });
  return out=>{
    assert.equal(ctx.eval,intrinsic,path);
    for (const k of names) assert.equal(Object.hasOwn(ctx,k),false,path);
    assert.equal(seen.length,spec.probes,path);
    if (spec.kind==="invoked") {
      assert.equal(out,undefined,path);
      const [count,argument,f]=new Script("[exprCallCount,evalValue,foo]").runInContext(ctx,{timeout:1000});
      assert.equal(count,1,path);
      assert.equal(seen[0],argument,path);
      assert.equal(seen[1],count,path);
      assert.equal(prototype(argument),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(argument),[],path);
      checkFunction(ctx,f,spec,path);
    } else {
      assert.notEqual(out,intrinsic,path);
      checkFunction(ctx,out,spec,path);
    }
  };
}

export const simpleFormal = makeObserver(cases,monitor);
