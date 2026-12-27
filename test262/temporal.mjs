// Only registered Temporal programs use the second native runtime. These
// are fresh ordinary Scripts, without a polyfill or an extension to PATH.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";

const entry = fileURLToPath(import.meta.url);
export const temporalNode = "v26.15.1";
const profiles = {
  temporalGetter: [],
  temporalOptions: [],
  temporalWall: [],
  temporalLimits: [],
  temporalOffset: [],
  temporalOffsetHelper: ["temporalHelpers.js"],
  temporalText: [],
  temporalTextHelper: ["temporalHelpers.js"],
  temporalInvalid: [],
  temporalBrand: [],
  temporalBuiltin: [],
  temporalSurface: ["propertyHelper.js"],
  temporalProperty: ["propertyHelper.js"],
  temporalConstructor: ["isConstructor.js"],
};
export const temporalProfile = profile => Object.hasOwn(profiles,profile);

export function temporalMetadata(row,profile) {
  const { path } = row;
  assert.ok(temporalProfile(profile),path);
  assert.ok(path.startsWith("test/built-ins/Temporal/"),path);
  const helpers = profiles[profile];
  if (profile === "temporalBrand") assert.deepEqual(row.features,["Symbol","Temporal"],path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],helpers,["assert.js","sta.js",...helpers]],path);
  assert.ok(row.features.includes("Temporal") && row.features.every(feature =>
    (profile === "temporalBrand" && feature === "Symbol") ||
    ["Temporal","Reflect.construct","arrow-function","Symbol.toStringTag"].includes(feature)),path);
}

function checked({ row, source, profile }) {
  temporalMetadata(row,profile);
  assert.equal(createHash("sha256").update(source).digest("hex"),row.sha256,row.path);
}

// The child returns a receipt for every path, source digest and mode, in
// order. A failed or missing execution cannot be offset by a duplicate.
export function observeTemporal(cases,harness) {
  if (!cases.length) return null;
  const executable = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(executable && isAbsolute(executable),"set TEST262_TEMPORAL_NODE to the absolute path of Node.js "+temporalNode);
  const helpers = new Map(), expected = [], known = new Set();
  for (const item of cases) {
    checked(item);
    const { row } = item;
    assert.ok(!known.has(row.path),row.path);
    known.add(row.path);
    for (const name of row.harness) {
      const source = harness.get(name);
      assert.equal(typeof source,"string",name);
      helpers.set(name,source);
    }
    for (const mode of row.modes) expected.push([row.path,row.sha256,mode]);
  }
  const input = JSON.stringify({ cases, helpers: [...helpers] });
  const output = execFileSync(executable, ["--unhandled-rejections=strict",entry], {
    input,encoding:"utf8",timeout:90000,maxBuffer:8*1024*1024,
    env:{ ...process.env, NODE_OPTIONS:"", NODE_PATH:"" },
    stdio:["pipe","pipe","inherit"],
  });
  const { node, runs } = JSON.parse(output);
  assert.equal(node,temporalNode);
  assert.deepEqual(runs,expected,"incomplete Temporal observations");
  return { node, files:cases.length, observations:runs.length };
}

if (process.argv[1] === entry) {
  assert.equal(process.version,temporalNode);
  const { cases, helpers } = JSON.parse(readFileSync(0,"utf8"));
  const scripts = new Map(helpers.map(([name,source]) =>
    [name,new Script(source,{ filename:"harness/"+name })]));
  // First access must occur in the Script's own realm. A host read of
  // ctx.Temporal can initialize lazy intrinsics under the host context.
  const init = new Script(`(() => {
    if (typeof Temporal !== "object" || Object.getPrototypeOf(Temporal) !== Object.prototype)
      throw new TypeError("missing local Temporal namespace");
    const keys = Object.getOwnPropertyNames(Temporal);
    const result = [Temporal];
    for (const name of keys) {
      const fn = Temporal[name];
      if (name !== "Now" && Object.getPrototypeOf(fn) !== Function.prototype)
        throw new TypeError("foreign Temporal constructor " + name);
      result.push(fn);
      if (name !== "Now") result.push(fn.prototype);
    }
    return result;
  })()`);
  const seen = new WeakSet();
  const runs = [];
  for (const item of cases) {
    checked(item);
    const { row,source } = item;
    for (const mode of row.modes) {
      const ctx = scriptContext({ codeGeneration:{ strings:false, wasm:false } });
      try {
        for (const intrinsic of init.runInContext(ctx,{ timeout:1000 })) {
          assert.ok(!seen.has(intrinsic),"reused Temporal intrinsic");
          seen.add(intrinsic);
        }
        for (const name of row.harness) scripts.get(name).runInContext(ctx,{ timeout:1000 });
        const text = (mode === "strict" ? '"use strict";\n' : "") + source;
        new Script(text,{ filename:row.path }).runInContext(ctx,{ timeout:1000 });
      } catch (error) {
        console.error("Temporal Script failed",row.path,mode,error?.message);
        throw error;
      }
      runs.push([row.path,row.sha256,mode]);
    }
  }
  console.log(JSON.stringify({ node:process.version,runs }));
}
