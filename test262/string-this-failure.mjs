import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sameChecks } from "./try-flow.mjs";

const standard = [
  "at","charAt","charCodeAt","codePointAt","concat","endsWith","includes","indexOf",
  "isWellFormed","lastIndexOf","localeCompare","match","matchAll","normalize","padEnd","padStart",
  "repeat","replace","replaceAll","search","slice","split","startsWith","substring",
  "toLocaleLowerCase","toLocaleUpperCase","toLowerCase","toString","toUpperCase","toWellFormed",
  "trim","trimEnd","trimStart","valueOf",
];
const legacy = ["substr","anchor","big","blink","bold","fixed","fontcolor","fontsize",
  "italics","link","small","strike","sub","sup","trimLeft","trimRight"];
const all = ["length","constructor",...standard,...legacy].sort();

export function requireStringSurface(ctx,path) {
  const proto = new Script("String.prototype").runInContext(ctx,{timeout:1000});
  assert.deepEqual(Object.getOwnPropertyNames(proto).sort(),all,path);
  assert.deepEqual(Object.getOwnPropertySymbols(proto),[Symbol.iterator],path);
  assert.equal(proto.trimLeft,proto.trimStart,path);
  assert.equal(proto.trimRight,proto.trimEnd,path);
  assert.equal(proto.length,0,path);
  for (const name of [...standard,...legacy,Symbol.iterator]) assert.equal(typeof proto[name],"function",path);
}

export function traceStringSurface(ctx,script,path) {
  requireStringSurface(ctx,path);
  const done = sameChecks(ctx,path,[["",""],["",""]]);
  const error = new Script("TypeError").runInContext(ctx,{timeout:1000});
  let checks = 0;
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args[0],error,path);
      assert.equal(args.length,3,path);
      const value = Reflect.apply(fn,self,args);
      checks++;
      return value;
    },
  });
  assert.equal(script.runInContext(ctx,{timeout:1000}),undefined,path);
  assert.equal(checks,104,path);
  done();
}
