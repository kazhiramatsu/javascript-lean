import assert from "node:assert/strict";
import { noFailure, makeObserver } from "./try-flow.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/property-accessors/S11.2.1_A4_T1.js",{"sha256":"3c1a7cb4171ac18bb7c172eb9673febabda09aa453f765eb683565f08f402ec8","profile":"accessorCatalogue","kind":"this","sites":28,"probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A4_T2.js",{"sha256":"48ae0617c30c14eb5be88f33a09415e7ea02af9baca0059c50a4b017df18e614","profile":"accessorCatalogue","kind":"Object","sites":8,"probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A4_T3.js",{"sha256":"3be8131c05a0d35e7eff8a45be66248a304bba9ba7f04ea8ba13e4326a3cbadc","profile":"accessorCatalogue","kind":"Function","sites":8,"probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A4_T4.js",{"sha256":"e5fc3ca2a718eca30d38ceff3274040b35e0457cbedf3b9e268c97fd12c0a373","profile":"accessorCatalogue","kind":"Array","sites":14,"probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A4_T5.js",{"sha256":"93b1c3844f611613f0b19bc7e77e4de10c4479215ce4f0305b3fec568fefe5e6","profile":"accessorCatalogue","kind":"String","sites":28,"probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A4_T6.js",{"sha256":"72aff9f0e2dc0a8f8fb053fa77ac93d12463419fec851773bd36ab4b1ac9ce8d","profile":"accessorCatalogue","kind":"Boolean","sites":8,"probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A4_T7.js",{"sha256":"bd18c6d9f435ca3dfc8740fdb204fa6752fd39f77171be63496d69fade47987b","profile":"accessorCatalogue","kind":"Number","sites":16,"probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A4_T8.js",{"sha256":"3269def6f1c4ea4e6d7b61a1d9efbfa1b6fd46f802c850041836589dfece1dce","profile":"accessorCatalogue","kind":"Math","sites":52,"probes":0}],
  ["test/language/expressions/property-accessors/S11.2.1_A4_T9.js",{"sha256":"50cb02f9a797aef6cd7a9dc9b167edb9b2b62735d8c74ada76d6a80c068f7a5e","profile":"accessorCatalogue","kind":"Date","sites":80,"probes":0}],
]);

const profiles = new Map([["accessorCatalogue",{flags:[],modes:["sloppy","strict"]}]]);
export const {verifyEval, requireSource, trace} = pinned(cases,profiles);

// The first operand and the failure message need not use the same path.
function questions(path,source,spec) {
  const sites = [];
  for (const line of source.split(/\r?\n/)) {
    if (!/^\s*if\b/.test(line)) continue;
    const m = /^\s*if\s*\(\s*typeof\s+\(?([A-Za-z][A-Za-z0-9_]*)(\.prototype)?(?:\.([A-Za-z0-9_]+)|\[['"]([A-Za-z0-9_]+)['"]\])\)?\s*(!==|===)\s*"(\w+)"\s*\)\s*throw\b/.exec(line);
    assert.ok(m,path);
    const [,name,proto,dot,bracket,op,expected] = m;
    assert.equal(name,spec.kind,path);
    const keys = name === "this" ? [] : [name];
    if (proto) keys.push("prototype");
    keys.push(dot ?? bracket);
    sites.push({keys,op,expected});
  }
  assert.equal(sites.length,spec.sites,path);
  return sites;
}

function snapshot(ctx,path,sites) {
  return sites.map(({keys,op,expected}) => {
    let value = ctx;
    const chain = [];
    for (const key of keys) {
      let owner = value;
      let descriptor;
      for (let depth=0; owner && depth<4; depth++) {
        descriptor = Object.getOwnPropertyDescriptor(owner,key);
        if (descriptor) break;
        owner = Object.getPrototypeOf(owner);
      }
      assert.ok(descriptor && Object.hasOwn(descriptor,"value"),path);
      assert.equal(Reflect.get(value,key),descriptor.value,path);
      value = descriptor.value;
      chain.push({owner,key,descriptor});
    }
    assert.equal(typeof value === expected,op === "!==",path);
    return chain;
  });
}

// Observe the first Get of each expression in a second realm. The
// immutable NaN and Infinity globals remain ordinary data properties.
function traceRoots(ctx,path,sites) {
  const done = noFailure(ctx,path);
  const expected = [];
  const reads = [];
  const installed = new Set();
  for (const {keys:[name]} of sites) {
    const descriptor = Object.getOwnPropertyDescriptor(ctx,name);
    assert.ok(descriptor,path);
    if (!descriptor.configurable) {
      assert.ok(name === "NaN" || name === "Infinity",path);
      continue;
    }
    expected.push(name);
    if (!installed.has(name)) {
      installed.add(name);
      assert.ok(Object.hasOwn(descriptor,"value"),path);
      Object.defineProperty(ctx,name,{
        configurable:true,enumerable:descriptor.enumerable,
        get() { reads.push(name); return descriptor.value; }
      });
    }
  }
  return result => {
    done();
    assert.equal(result,undefined,path);
    assert.deepEqual(reads,expected,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  requireSource(row,spec,source);
  const path = row.path;
  const sites = questions(path,source,spec);
  const before = snapshot(ctx,path,sites);
  const clear = noFailure(ctx,path);
  return result => {
    clear();
    assert.equal(result,undefined,path);
    for (const chain of before) for (const {owner,key,descriptor} of chain) {
      const now = Object.getOwnPropertyDescriptor(owner,key);
      assert.ok(now,path);
      assert.equal(now.value,descriptor.value,path);
      assert.equal(now.configurable,descriptor.configurable,path);
      assert.equal(now.writable,descriptor.writable,path);
      assert.equal(now.enumerable,descriptor.enumerable,path);
    }
    trace(row,mode,spec,source,t => traceRoots(t,path,sites));
  };
}
export const accessorCatalogue = makeObserver(cases,monitor);
