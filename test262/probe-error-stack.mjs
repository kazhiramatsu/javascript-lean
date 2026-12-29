// Probe for the 21 May 2026 TC39 Error Stack Accessor Stage 3 draft.
// Eight fixed Test262 scripts with pinned harnesses, with no eval or host hooks.
import assert from "node:assert/strict";
import { constants, createContext, Script } from "node:vm";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { join } from "node:path";

const hashes = {
  "assert.js": "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48",
  "sta.js": "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35",
  "nativeErrors.js": "601b5841cc3df18b72c3b5ce35c4d737acb3843c733b786991461ec5a6184508",
  "isConstructor.js": "68e1a3e4565a8d33ea7fc918627fbbf446bcf14d7a939777616b2b545a5e7d32",
  "proxyTrapsHelper.js": "0fb687804ab799e320c5dc4a0d4316162e6a14c286873405d881a151cb15787a",
  "propertyHelper.js": "e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"
};
const cases = [
  {
    "path": "test/built-ins/Error/prototype/stack/getter-error-instance.js",
    "sha256": "5214aced9ef3d5ee13b99ca6098e1a01cda705477a7ae01fd36a459284984c5c",
    "harness": [
      "assert.js",
      "sta.js",
      "nativeErrors.js"
    ]
  },
  {
    "path": "test/built-ins/Error/prototype/stack/getter-not-a-constructor.js",
    "sha256": "9dd387d70abd2facb094959507409e3b0ce4eb3b9a2fbbc0115759b6490be527",
    "harness": [
      "assert.js",
      "sta.js",
      "isConstructor.js"
    ]
  },
  {
    "path": "test/built-ins/Error/prototype/stack/instance-no-own-stack.js",
    "sha256": "6e3561587c6919620d593b7e57041f41d8096f49c16f5549218e2ceae43f37a4",
    "harness": [
      "assert.js",
      "sta.js",
      "nativeErrors.js"
    ]
  },
  {
    "path": "test/built-ins/Error/prototype/stack/instance-not-enumerable.js",
    "sha256": "dec2cd0c59748c9d42489b75d7824eff8a1d66c04b69a1cf3144fd60549302d3",
    "harness": [
      "assert.js",
      "sta.js",
      "nativeErrors.js"
    ]
  },
  {
    "path": "test/built-ins/Error/prototype/stack/prop-desc.js",
    "sha256": "46b553b544f20bac8d21a0571d8adc682f28b571d147280fc158254731dc50b4",
    "harness": [
      "assert.js",
      "sta.js",
      "propertyHelper.js"
    ]
  },
  {
    "path": "test/built-ins/Error/prototype/stack/setter-creates-own-property.js",
    "sha256": "7383bac5b7ca2c479a06362289ac51bb7c4437ec7cce052cde6e920a74e383a9",
    "harness": [
      "assert.js",
      "sta.js",
      "nativeErrors.js",
      "propertyHelper.js"
    ]
  },
  {
    "path": "test/built-ins/Error/prototype/stack/setter-not-a-constructor.js",
    "sha256": "ee3282caa6a3805a7ba8e3c80f8eaf1c19f5eada9d775f10def88b56e6396ea3",
    "harness": [
      "assert.js",
      "sta.js",
      "isConstructor.js"
    ]
  },
  {
    "path": "test/built-ins/Error/prototype/stack/setter-receiver-is-prototype.js",
    "sha256": "1971669235df1762a8f569c877ce2e0449eda092ff874ee00ea32a9f02484faa",
    "harness": [
      "assert.js",
      "sta.js"
    ]
  }
];
const root = process.argv[2];
assert.ok(root && constants.DONT_CONTEXTIFY);
function load(relative,digest) {
  const raw = readFileSync(join(root,relative));
  assert.equal(createHash("sha256").update(raw).digest("hex"),digest,relative);
  const text = new TextDecoder("utf-8",{fatal:true,ignoreBOM:true}).decode(raw);
  assert.deepEqual(Buffer.from(text),raw,relative);
  return text;
}
function shape(obj) {
  const d = Object.getOwnPropertyDescriptor(obj,"stack");
  return d ? [typeof d.get,typeof d.set,d.enumerable,d.configurable] : null;
}
const rows = [];
for (const test of cases) {
  const source = load(test.path,test.sha256);
  for (const strict of [false,true]) {
    const ctx = createContext(constants.DONT_CONTEXTIFY,{codeGeneration:{strings:false,wasm:false}});
    for (const name of test.harness) {
      const p = "harness/"+name;
      new Script(load(p,hashes[name]),{filename:p}).runInContext(ctx,{timeout:1000});
    }
    const E = ctx.Error, Type = ctx.TypeError, Test = ctx.Test262Error;
    const row = {
      path:test.path,strict,proto:shape(E.prototype),own:shape(new E()),
    };
    const script = new Script((strict ? '"use strict";\n' : "")+source,{filename:test.path});
    try {
      const answer = script.runInContext(ctx,{timeout:1000});
      row.completion = "normal";
      row.resultType = typeof answer;
    } catch (err) {
      const p = Object.getPrototypeOf(err);
      if (p !== Type.prototype && p !== Test.prototype) throw err;
      row.completion = p === Type.prototype ? "TypeError" : "Test262Error";
      row.message = err.message;
      row.frames = typeof err.stack === "string" ?
        err.stack.split("\n").filter(line => line.includes(test.path) || line.includes("harness/")).slice(0,5) : [];
      row.failureLine = row.frames.find(line=>line.includes(test.path)) ?? null;
    }
    rows.push(row);
  }
}
console.log(JSON.stringify({node:process.version,v8:process.versions.v8,rows},null,2));
