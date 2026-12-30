import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/reserved-words/unreserved-words.js",{"sha256":"2ccef5f751a97c9f0ed50c4c377a632ea7f6c72c8e4d2b7d57c5ea33df2203cd","kind":"globals","probes":0,"profile":"wordTable","names":["and","and_eq","as","asm","assert","auto","base","bitand","bitor","bool","byvalue","checked","clone","comment","compl","const_cast","decimal","delegate","dynamic_cast","explicit","extern","equals","event","finalize","fixed","friend","foreach","future","getClass","generic","hashCode","implicit","infinity","inline","inner","internal","is","lock","mutable","namespace","not","notify","notifyAll","not_eq","object","operator","or","or_eq","out","outer","override","params","readonly","reinterpret_cast","ref","register","sbyte","signed","sizeof","stackalloc","static_cast","string","strictfp","struct","template","toString","typedef","typeid","uint","unchecked","undefiend","union","unsafe","unsigned","use","using","ushort","valueOf","virtual","wait","wchar_t","xor","xor_eq"]}],
]);

function monitor(ctx,row,mode,spec) {
  const { path } = row;
  const { names } = spec;
  const own = Object.getOwnPropertyDescriptor;
  const keys = Reflect.ownKeys;
  const before = new Set(keys(ctx));
  const original = ctx.assert;
  const inherited = ctx.Object.prototype;
  const protoString = inherited.toString;
  const protoValue = inherited.valueOf;
  assert.equal(typeof original,"function",path);
  assert.equal(typeof protoString,"function",path);
  assert.equal(typeof protoValue,"function",path);
  assert.equal(names.length,83,path);
  assert.equal(new Set(names).size,names.length,path);
  const property = value => ({value,writable:true,enumerable:true,configurable:false});
  for (const key of names) {
    if (key === "assert") assert.deepEqual(own(ctx,key),property(original),path);
    else assert.equal(own(ctx,key),undefined,path);
  }
  assert.equal(ctx.toString,protoString,path);
  assert.equal(ctx.valueOf,protoValue,path);
  return result => {
    assert.equal(result,mode === "strict" ? "use strict" : undefined,path);
    const fresh = new Set(keys(ctx).filter(key=>!before.has(key)));
    assert.deepEqual(fresh,new Set(names.filter(key=>key !== "assert")),path);
    for (const key of names) assert.deepEqual(own(ctx,key),property(1),path);
    assert.equal(inherited.toString,protoString,path);
    assert.equal(inherited.valueOf,protoValue,path);
    assert.equal(typeof original.sameValue,"function",path);
  };
}
export const wordTable = makeObserver(cases,monitor);
