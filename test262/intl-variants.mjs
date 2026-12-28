// ECMA-402 (2026) §15.3.23. The pinned runtime has no variants
// descriptor. Recheck both the uncaught failures and the passing test
// that catches a TypeError before it reaches the getter.
import { traceMissingGetter } from "./intl-brand.mjs";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { Script } from "node:vm";

const root = "test/intl402/Locale/prototype/variants/";
const rows = new Map([
  [root+"name.js",["e1e515565bbaf7efd9ec2eb62c26042ad7cad3125d382f83e885ff783c52e7f2","get"]],
  [root+"prop-desc.js",["5f02fed53386fd6588585b3c51dc5551a919953a1427a1e24489be11c0bd3c27","set"]],
]);

export const variantPaths = Object.freeze([...rows.keys()]);
export const variantBrandPath = root+"branding.js";
rows.set(variantBrandPath,["3f347bb8f318041fff4d390ed4cf2e7b04e8cc68c346305bd8da0096984636c7","get"]);
export const variantPath = path => rows.has(path);
export const variantField = path => rows.get(path)?.[1];

export function validateVariant(row,profile = "intlGetter") {
  const brand = row.path === variantBrandPath;
  assert.equal(profile,brand ? "intlBrand" : "intlGetter",row.path);
  const includes = brand ? [] : ["propertyHelper.js"];
  assert.ok(variantPath(row.path),row.path);
  assert.equal(row.sha256,rows.get(row.path)[0],row.path);
  assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
    ["positive",null,["sloppy","strict"],[],["Intl.Locale"],includes,
      ["assert.js","sta.js",...includes]],row.path);
}

function query(ctx,source) {
  return new Script(source).runInContext(ctx,{timeout:1000});
}

export function variantFailure(ctx,run,field) {
  const {owner,type} = query(ctx,"({owner:Intl.Locale.prototype,type:TypeError})");
  assert.equal(Object.getOwnPropertyDescriptor(owner,"variants"),undefined);
  const message = "Cannot read properties of undefined (reading '"+field+"')";
  assert.throws(run,e => e?.constructor === type && e instanceof type && e.message === message);
}

export function observeVariant(row,source,fresh,profile) {
  validateVariant(row,profile);
  assert.equal(createHash("sha256").update(source).digest("hex"),row.sha256,row.path);
  for (const mode of row.modes) {
    const text = (mode === "strict" ? '"use strict";\n' : "") + source;
    const script = new Script(text,{filename:row.path});
    const ctx = fresh(), traced = fresh();
    assert.notEqual(ctx,traced,row.path);
    const field = variantField(row.path);
    const brand = row.path === variantBrandPath;
    if (brand) {
      const owner = query(ctx,"Intl.Locale.prototype");
      assert.equal(Object.getOwnPropertyDescriptor(owner,"variants"),undefined,row.path);
      script.runInContext(ctx,{timeout:1000});
    } else variantFailure(ctx,() => script.runInContext(ctx,{timeout:1000}),field);

    // Observe the exact missing lookup separately, leaving the primary run untouched.
    const {obj,owner} = query(traced,"({obj:Object,owner:Intl.Locale.prototype})");
    const key = "getOwnPropertyDescriptor";
    const original = Object.getOwnPropertyDescriptor(obj,key);
    const events = [];
    const value = new Proxy(original.value,{
      apply(fn,self,args) {
        const result = Reflect.apply(fn,self,args);
        events.push([self===obj,args.length,args[0]===owner,args[1],result]);
        return result;
      }
    });
    Object.defineProperty(obj,key,{...original,value});
    try {
      if (brand) traceMissingGetter(traced,script,row.path);
      else variantFailure(traced,() => script.runInContext(traced,{timeout:1000}),field);
      assert.deepEqual(events,[[true,2,true,"variants",undefined]],row.path);
    } finally {
      Object.defineProperty(obj,key,original);
      assert.deepEqual(Object.getOwnPropertyDescriptor(obj,key),original,row.path);
    }
  }
  return row.modes.length;
}
