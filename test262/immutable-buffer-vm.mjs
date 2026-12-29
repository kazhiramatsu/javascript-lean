import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { immutableNode, immutableFlag } from "./typed-immutable.mjs";

const helpers = new Map([
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
  ["testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0"],
  ["compareArray.js","3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
  ["propertyHelper.js","e2c648048dd2e51b393f1a65391d7348e148ac3646b38f34ae169790f513692e"],
  ["isConstructor.js","68e1a3e4565a8d33ea7fc918627fbbf446bcf14d7a939777616b2b545a5e7d32"],
  ["detachArrayBuffer.js","d487a9c3c7d51b7e9d66c5fce89929ab3d09a6341d21a833e38f9caba6bf2e0e"],
]);

// Keep proposal flags, engine versions and host hooks out of ordinary Script execution.
export function immutableBufferVM(url,cases,instrument,prepare) {
  const entry = fileURLToPath(url);
  const identify = path => cases.get(path)?.profile;

  function metadata(row,profile) {
    const spec = cases.get(row.path);
    assert.ok(spec,row.path);
    assert.equal(profile,spec.profile,row.path);
    assert.equal(row.sha256,spec.sha256,row.path);
    const {features,includes} = spec;
    assert.deepEqual([row.phase,row.type,row.modes,row.flags,row.features,row.includes,row.harness],
      ["positive",null,["sloppy","strict"],[],features,includes,["assert.js","sta.js",...includes]],row.path);
  }

  function validate({row,source,profile,scripts}) {
    metadata(row,profile);
    assert.equal(sha256(source),row.sha256,row.path);
    for (const name of row.harness) {
      assert.ok(helpers.has(name),name);
      assert.equal(typeof scripts[name],"string",name);
      assert.equal(sha256(scripts[name]),helpers.get(name),name);
    }
    return cases.get(row.path);
  }

  function observe({row,source,profile},harness) {
    const scripts = Object.fromEntries(row.harness.map(n => [n,harness.get(n)]));
    const input = {row,source,profile,scripts};
    const spec = validate(input);
    const exe = process.env.TEST262_TEMPORAL_NODE;
    assert.ok(exe && isAbsolute(exe),"expected pinned Node "+immutableNode);
    const fullGrid = profile==="typedImmutableBufferConversions" && spec.slice===true;
    const result = JSON.parse(execFileSync(exe,[immutableFlag,"--unhandled-rejections=strict",entry],{
      input:JSON.stringify(input),stdio:"pipe",encoding:"utf8",timeout:fullGrid ? 45000 : 12000,
      env:{...process.env,NODE_OPTIONS:""},
    }));
    assert.deepEqual(result,{hash:row.sha256,profile,modes:row.modes,
      observations:row.modes.length*spec.probes},row.path);
    return row.modes.length;
  }

  if (process.argv[1] === entry) {
    const input = JSON.parse(readFileSync(0,"utf8"));
    const {row,source,profile,scripts} = input;
    const spec = validate(input);
    assert.equal(process.version,immutableNode);
    assert.ok(process.execArgv.includes(immutableFlag));
    const modes = [];
    let observations = 0;
    const realms = new Set();
    for (const mode of row.modes) {
      const text = (mode === "strict" ? '"use strict";\n' : "") + source;
      const script = new Script(text,{filename:row.path});
      for (const auxiliary of [false,true]) {
        const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
        assert.ok(!realms.has(ctx.ArrayBuffer));
        realms.add(ctx.ArrayBuffer);
        assert.equal(typeof ctx.ArrayBuffer.prototype.transferToImmutable,"function");
        const check = prepare?.(ctx,spec,row.path);
        for (const name of row.harness)
          new Script(scripts[name],{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
        const finish = auxiliary ? instrument(ctx,spec,row.path) : null;
        // Four fresh-VM executions in the process check 38,893 assertions each.
        const fullGrid = profile==="typedImmutableBufferConversions" && spec.slice===true;
        const answer = script.runInContext(ctx,{timeout:fullGrid ? 10000 : 1000});
        assert.equal(answer,spec.completion,row.path);
        check?.();
        if (auxiliary) {
          const count = finish();
          assert.equal(count,spec.probes,row.path);
          observations += count;
        }
      }
      modes.push(mode);
    }
    console.log(JSON.stringify({hash:sha256(source),profile,modes,observations}));
  }

  return {identify,metadata,observe};
}
