// Proposals for import text and import bytes. Only the text loader is
// native. For bytes the host supplies a synthetic default export backed
// by an actual immutable ArrayBuffer. V8 links and runs the entry.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { basename, dirname, isAbsolute, join } from "node:path";
import { fileURLToPath } from "node:url";
import vm, { Script } from "node:vm";
import { scripts } from "./function-checked.mjs";
import { sha256 } from "./inventory.mjs";
import graphs from "./module-payload.json" with {type:"json"};

const entry = fileURLToPath(import.meta.url);
const runtime = "v26.15.1";
const compare = "compareArray.js";
const hashes = new Map([...scripts,
  [compare,"3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d"],
]);
const text = "moduleText", binary = "moduleBytes";
export const payload = profile => profile === text || profile === binary;
export const payloadProfile = path => Object.hasOwn(graphs,path) ? graphs[path].profile : undefined;

function inputs(row) {
  const specifier = graphs[row.path].request;
  assert.match(specifier,/^\.\/[A-Za-z_$][\w$.-]*$/);
  return specifier === "./" + basename(row.path) ? [] : [specifier];
}

export function payloadMetadata(row,profile) {
  const {path} = row;
  assert.ok(payload(profile),path);
  assert.equal(payloadProfile(path),profile,path);
  assert.equal(row.sha256,graphs[path].root,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes],["positive",null,["module"],["module"]],path);
  const includes = profile === binary ? [compare] : [];
  const features = profile === binary ? ["immutable-arraybuffer","import-bytes"] : ["import-text"];
  assert.deepEqual(row.features,["import-attributes",...features],path);
  assert.deepEqual(row.includes,includes,path);
  assert.deepEqual(row.harness,[...scripts.keys(),...includes],path);
  if (!inputs(row).length) {
    assert.equal(profile,text,path);
    assert.equal(graphs[path].input,row.sha256,path);
  }
}

// Text remains UTF-8. The graph transport for a binary dependency uses
// lowercase pairs. Its receipt always binds the original file bytes.
export function payloadBytes(source,digest) {
  assert.equal(typeof source,"string");
  const raw = Buffer.from(source,"hex");
  assert.equal(raw.toString("hex"),source,"invalid binary graph encoding");
  assert.equal(sha256(raw),digest,"binary input digest");
  return raw;
}

export function payloadInputs(inventory,row,names,profile) {
  payloadMetadata(row,profile);
  assert.deepEqual(names,inputs(row),row.path);
  return names.map(specifier => {
    const path = join(dirname(row.path),specifier);
    const record = inventory.auxiliary.get(path);
    assert.ok(record && record.path === path,path);
    const digest = graphs[row.path].input;
    assert.equal(record.sha256,digest,path);
    const source = profile === text ? inventory.read(record) : inventory.bytes(record).toString("hex");
    if (profile === text) assert.equal(sha256(source),digest,path);
    else payloadBytes(source,digest);
    return {specifier,path,sha256:digest,source};
  });
}

function validate({row,profile,source,dependencies,helpers}) {
  payloadMetadata(row,profile);
  const {path} = row;
  assert.equal(sha256(source),row.sha256,path);
  assert.deepEqual(Object.keys(helpers),row.harness,path);
  for (const name of row.harness) assert.equal(sha256(helpers[name]),hashes.get(name),name);
  assert.deepEqual(dependencies.map(d => d.specifier),inputs(row),path);
  for (const d of dependencies) {
    assert.equal(d.path,join(dirname(path),d.specifier),path);
    assert.equal(d.sha256,graphs[path].input,path);
    if (profile === binary) payloadBytes(d.source,d.sha256);
    else assert.equal(sha256(d.source),d.sha256,path);
  }
}

const flags = profile => profile === text ? ["--experimental-import-text"] :
  ["--experimental-vm-modules","--js-immutable-arraybuffer"];

export function observePayload({row,source,profile,dependencies},harness) {
  const helpers = Object.fromEntries(row.harness.map(n => [n,harness.get(n)]));
  const input = {row,source,profile,dependencies,helpers};
  validate(input);
  const exe = process.env.TEST262_TEMPORAL_NODE;
  assert.ok(exe && isAbsolute(exe),"expected pinned Node " + runtime);
  const result = JSON.parse(execFileSync(exe,[...flags(profile),"--unhandled-rejections=strict",entry],{
    input:JSON.stringify(input),stdio:"pipe",encoding:"utf8",timeout:10000,
    env:{...process.env,NODE_OPTIONS:""},
  }));
  assert.deepEqual(result,{root:row.sha256,input:graphs[row.path].input,profile},row.path);
  return 1;
}

async function runText({row,source,dependencies}) {
  const root = "./"+basename(row.path);
  const {request} = graphs[row.path];
  const data = dependencies.length ? dependencies[0].source : source;
  const url = name => "js-lean://payload/"+name.slice(2);
  const loads = [], requests = [];
  const hook = registerHooks({
    resolve(name,{parentURL,importAttributes}) {
      const from = parentURL === import.meta.url ? "host" : parentURL;
      requests.push([from,name,{...importAttributes}]);
      assert.ok(name === root || name === request);
      return {shortCircuit:true,url:url(name)};
    },
    load(address,{importAttributes}) {
      loads.push([address,{...importAttributes}]);
      const reading = importAttributes.type === "text";
      assert.equal(address,url(reading ? request : root));
      return {shortCircuit:true,source:reading ? data : source,format:reading ? "text" : "module"};
    },
  });
  try {
    await import(root);
    assert.deepEqual(requests,[["host",root,{}],[url(root),request,{type:"text"}]],row.path);
    assert.deepEqual(loads,[[url(root),{}],[url(request),{type:"text"}]],row.path);
    const ns = await import(request,{with:{type:"text"}});
    assert.deepEqual(Object.getOwnPropertyNames(ns),["default"],row.path);
    assert.equal(ns.default,data,row.path);
    assert.equal(loads.length,2,row.path);
    return sha256(ns.default);
  } finally {
    hook.deregister();
  }
}

async function runBytes({row,source,dependencies:[file]}) {
  const original = payloadBytes(file.source,file.sha256);
  // Copy out of Node's pooled Buffer, so offsets and neighboring bytes
  // cannot be observed through the exported view.
  const copy = new Uint8Array(original);
  const block = copy.buffer.transferToImmutable();
  assert.ok(copy.buffer.detached);
  const view = new Uint8Array(block);
  const synthetic = new vm.SyntheticModule(["default"],function () {
    this.setExport("default",view);
  },{identifier:file.specifier});
  const root = new vm.SourceTextModule(source,{identifier:"./"+basename(row.path)});
  let requests = 0;
  await root.link((specifier,referrer,{attributes}) => {
    assert.equal(++requests,1,row.path);
    assert.equal(referrer,root,row.path);
    assert.equal(specifier,file.specifier,row.path);
    assert.deepEqual({...attributes},{type:"bytes"},row.path);
    return synthetic;
  });
  await root.evaluate({timeout:1000});
  assert.equal(requests,1,row.path);
  assert.equal(root.status,"evaluated",row.path);
  assert.deepEqual(Object.getOwnPropertyNames(synthetic.namespace),["default"],row.path);
  assert.equal(synthetic.namespace.default,view,row.path);
  assert.ok(block.immutable && !block.detached,row.path);
  assert.equal(view.byteLength,original.length,row.path);
  return sha256(view);
}

if (process.argv[1] === entry) {
  const test = JSON.parse(readFileSync(0,"utf8"));
  validate(test);
  assert.equal(process.version,runtime);
  const {row,profile,helpers} = test;
  for (const flag of flags(profile)) assert.ok(process.execArgv.includes(flag));
  for (const name of row.harness) {
    new Script(helpers[name],{filename:"harness/"+name}).runInThisContext({timeout:1000});
  }
  const input = profile === text ? await runText(test) : await runBytes(test);
  console.log(JSON.stringify({root:sha256(test.source),input,profile}));
}
