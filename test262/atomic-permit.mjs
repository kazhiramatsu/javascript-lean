import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { atomicPermitMetadata, validateAtomicPermit } from "./atomic-permit-plan.mjs";

export { atomicPermitFor, usesAtomicPermit, atomicPermitMetadata } from "./atomic-permit-plan.mjs";

const child=fileURLToPath(new URL("./atomic-permit-child.mjs",import.meta.url));
function request(packet) {
  const plan=validateAtomicPermit(packet);
  const result=spawnSync(process.execPath,["--disallow-code-generation-from-strings",child],{
    encoding:"utf8",input:JSON.stringify(packet),timeout:8500,maxBuffer:1024*1024,
    env:{NODE_OPTIONS:"",LANG:"C"},killSignal:"SIGKILL",
  });
  if (result.error) throw result.error;
  assert.equal(result.status,0,result.stderr||result.signal||"Nonblocking child failed");
  assert.equal(result.signal,null);
  const observed=JSON.parse(result.stdout);
  assert.deepEqual(observed,{
    action:packet.action,node:process.version,plan,
    controls:["allowed","denied","fresh-denied"],
    plain:plan?1:0,observed:plan?1:0,verified:true
  });
  return observed;
}

export function observeAtomicPermit() {
  return request({action:"probe"});
}

// Keep the permission change inside a single process for each pinned
// Script and language mode. No application code runs in the parent.
export function runAtomicPermit({row,source,profile},harness,mode) {
  atomicPermitMetadata(row,profile);
  const files=row.harness.map(name=>[name,harness.get(name)]);
  return request({action:"run",row,source,profile,mode,files});
}
