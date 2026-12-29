// Native ShadowRealm.importValue uses the working directory for these
// relative requests. Give every observation its own directory and child.
// The fixed primary runtime is the only engine admitted for this flag.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { Script } from "node:vm";
import { scripts } from "./function-checked.mjs";
import { sha256 } from "./inventory.mjs";

const roots = new Map([
  ["test/built-ins/ShadowRealm/prototype/importValue/import-value.js", {
    sha256:"7fb1b584d31e396b85fc43693d98875a4004d71d4100a815d43eb7e601dd3c66",
    specifier:"./import-value_FIXTURE.js",
    dependency:"ee21e85627f0bc77217e7fce757d177473e1289ae07f0b386c2990a4e170cb5f",
    key:"x", value:1,
  }],
  ["test/built-ins/ShadowRealm/prototype/importValue/throws-if-import-value-does-not-exist.js", {
    sha256:"46fe93bd42f6467c53c740a8052bcad002d5c87210747e5e153650c49552e233",
    specifier:"./import-value_FIXTURE.js",
    dependency:"ee21e85627f0bc77217e7fce757d177473e1289ae07f0b386c2990a4e170cb5f",
    key:"y", message:"The requested module './import-value_FIXTURE.js' does not provide an export named 'y'",
  }],
  ["test/built-ins/ShadowRealm/prototype/importValue/throws-typeerror-import-syntax-error.js", {
    sha256:"eaddd3aeed05c43cc0d4ea4e513b6d04775b4c23624a96cef8996d9e9cf79398",
    specifier:"./import-value_syntax_error_FIXTURE.js",
    dependency:"ea29fcbc89e2fc86adee3b2a1674fb8c98d78d8b2c1f9c5d22da877b8a61f293",
    key:"y", message:"Cannot import in ShadowRealm (SyntaxError: Unexpected identifier 'is')",
  }],
  ["test/built-ins/ShadowRealm/prototype/importValue/throws-typeerror-import-throws.js", {
    sha256:"1c5e9342e4cecc32b3a0b7f59527191846c671c500c479bcc66e262544908bf8",
    specifier:"./import-value_throws_FIXTURE.js",
    dependency:"91128ad989065be8f7220ae975e5352f9097cfeb414df3f7156cc6b4bf5b7816",
    key:"y", message:"Cannot import in ShadowRealm (Error: foobar)",
  }],
]);
const digests = new Map([...scripts,
  ["doneprintHandle.js","01282de15feb05d865dfc2cdfc68f59d8e760eb7d81a14ade3bc08cbc8520add"]]);
const entry = fileURLToPath(import.meta.url);
const flag = "--harmony-shadow-realm";

export const shadowProfile = path => roots.has(path) ? "moduleShadow" : undefined;

export function shadowMetadata(row,profile,names) {
  const {path} = row;
  const spec = roots.get(path);
  assert.ok(spec,path);
  assert.equal(profile,"moduleShadow",path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.modes,row.includes,row.harness],
    ["positive",null,["ShadowRealm"],["async","module"],["module"],[],[...digests.keys()]],path);
  if (names !== undefined) assert.deepEqual(names,[spec.specifier],path);
  return spec;
}

function validate({row,source,profile,dependencies,helpers}) {
  const {path} = row;
  const spec = shadowMetadata(row,profile,dependencies.map(d => d.specifier));
  assert.equal(sha256(source),spec.sha256,path);
  const [dep] = dependencies;
  assert.match(dep.specifier,/^\.\/[A-Za-z0-9_-]+\.js$/);
  assert.equal(dep.path,join(dirname(path),dep.specifier),path);
  assert.equal(dep.sha256,spec.dependency,path);
  assert.equal(sha256(dep.source),spec.dependency,path);
  assert.deepEqual(Object.keys(helpers),row.harness,path);
  for (const [name,digest] of digests) assert.equal(sha256(helpers[name]),digest,path);
  return spec;
}

export function observeShadow({row,source,profile,dependencies},harness) {
  const test = {row,source,profile,dependencies,
    helpers:Object.fromEntries(row.harness.map(name => [name,harness.get(name)]))};
  validate(test);
  assert.equal(process.version,"v25.2.1");
  const cwd = mkdtempSync(join(tmpdir(),"js-lean-shadow-"));
  try {
    writeFileSync(join(cwd,"package.json"),'{"type":"module"}',{flag:"wx"});
    writeFileSync(join(cwd,basename(row.path)),source,{flag:"wx"});
    const [dep] = dependencies;
    writeFileSync(join(cwd,dep.specifier),dep.source,{flag:"wx"});
    for (const trace of [false,true]) {
      const printed = execFileSync(process.execPath,[flag,"--unhandled-rejections=strict",entry],{
        cwd,env:{...process.env,NODE_OPTIONS:""},encoding:"utf8",timeout:12000,
        maxBuffer:1024*1024,input:JSON.stringify({test,trace}),
      });
      assert.deepEqual(JSON.parse(printed),{path:row.path,trace,completed:1});
    }
    return 1;
  } finally {
    rmSync(cwd,{recursive:true,force:true});
  }
}

function monitor(spec) {
  const calls = [], assertions = [];
  const proto = ShadowRealm.prototype;
  proto.importValue = new Proxy(proto.importValue,{apply(fn,self,args) {
    const promise = Reflect.apply(fn,self,args);
    calls.push({args,promise});
    return promise;
  }});
  globalThis.assert.sameValue = new Proxy(globalThis.assert.sameValue,{apply(fn,self,args) {
    assertions.push(args);
    return Reflect.apply(fn,self,args);
  }});
  return async () => {
    assert.equal(calls.length,1);
    const [{args,promise}] = calls;
    assert.deepEqual(args,[spec.specifier,spec.key]);
    assert.equal(Object.getPrototypeOf(promise),Promise.prototype);
    assert.equal(assertions.length,2);
    const [initial,observed] = assertions;
    assert.deepEqual(initial.slice(0,2),["function","function"]);
    // Wait until the original chain has finished before subscribing.
    const [out] = await Promise.allSettled([promise]);
    if (Object.hasOwn(spec,"value")) {
      assert.deepEqual(out,{status:"fulfilled",value:spec.value});
      assert.deepEqual(observed,[spec.value,spec.value]);
    } else {
      assert.equal(out.status,"rejected");
      assert.equal(Object.getPrototypeOf(out.reason),TypeError.prototype);
      assert.equal(out.reason.message,spec.message);
      assert.equal(observed[0],TypeError.prototype);
      assert.equal(observed[1],TypeError.prototype);
    }
  };
}

async function main({test,trace}) {
  assert.equal(process.version,"v25.2.1");
  assert.ok(process.execArgv.includes(flag));
  const spec = validate(test);
  const path = test.row.path;
  const url = pathToFileURL(join(process.cwd(),basename(path)));
  assert.equal(readFileSync(url,"utf8"),test.source);
  assert.equal(readFileSync(spec.specifier,"utf8"),test.dependencies[0].source);
  const printed = [], completed = [], done = Promise.withResolvers();
  globalThis.print = (...args) => printed.push(args);
  for (const [name,body] of Object.entries(test.helpers)) {
    new Script(body,{filename:"harness/"+name}).runInThisContext({timeout:1000});
  }
  globalThis.$DONE = new Proxy(globalThis.$DONE,{apply(fn,self,args) {
    completed.push(args);
    const result = Reflect.apply(fn,self,args);
    done.resolve();
    return result;
  }});
  const verify = trace ? monitor(spec) : null;
  await import(url.href);
  await done.promise;
  await new Promise(resolve => setImmediate(resolve));
  assert.deepEqual(completed,[[undefined]],path);
  assert.deepEqual(printed,[["Test262:AsyncTestComplete"]],path);
  if (verify) await verify();
  process.stdout.write(JSON.stringify({path,trace,completed:completed.length}));
}

if (entry === process.argv[1]) await main(JSON.parse(readFileSync(0,"utf8")));
