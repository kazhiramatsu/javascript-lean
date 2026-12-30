import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { iteration } from "./sm-iteration-gc.mjs";

export const smGeneratorGcNode="v25.2.1";
export const smGeneratorGcFlag="--expose-gc";
const flags=[smGeneratorGcFlag,"--unhandled-rejections=strict"];
const entry=fileURLToPath(import.meta.url);
const helpers=new Map([
  ["sm/non262-generators-shell.js","a489ee0e718066080dae7766f4884e1f69ede4e6391b1372f022818e6c90bad6"],
  ["assert.js","206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48"],
  ["sta.js","1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35"],
]);

const profiles=new Map([
  ["test/staging/sm/generators/iteration.js",{
    sha256:"2a3d004eed93bb19a88c2b33770b0394e46755d29f9eb1227e5abe73d9794696",profile:"smIterationGc",
    flags:["noStrict"],modes:["sloppy"],includes:["sm/non262-generators-shell.js"],
    collections:9,strings:true,install:iteration,
  }],
  ["test/staging/sm/generators/gen-with-call-obj.js",{
    sha256:"eb45f4572be657cd1d8f801dcdaf1525d2975fa3fca0e31ae07c6e7d46df58b5",profile:"smCapturedGc",
    flags:[],modes:["sloppy","strict"],includes:[],collections:3,strings:false,
    install:captured,
  }],
]);

export const smGeneratorGcProfile=path=>profiles.get(path)?.profile;
export const smGeneratorGcPaths=profile=>[...profiles.keys()].filter(p=>smGeneratorGcProfile(p)===profile).sort();

export function validateSmGeneratorGc(row,profile) {
  const spec=profiles.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(row.sha256,spec.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,spec.flags,spec.modes,["host-gc-required"],spec.includes,["assert.js","sta.js",...spec.includes]],row.path);
}

function validate({row,source,profile,scripts}) {
  validateSmGeneratorGc(row,profile);
  assert.equal(typeof source,"string");
  assert.equal(sha256(source),row.sha256,row.path);
  assert.deepEqual(Object.keys(scripts),row.harness,row.path);
  for (const name of row.harness) {
    assert.ok(helpers.has(name),name);
    assert.equal(typeof scripts[name],"string");
    assert.equal(sha256(scripts[name]),helpers.get(name),name);
  }
}

export function observeSmGeneratorGc({row,source,profile},harness) {
  validateSmGeneratorGc(row,profile);
  const scripts=Object.fromEntries(row.harness.map(name=>[name,harness.get(name)]));
  const input={row,source,profile,scripts};
  validate(input);
  assert.equal(process.version,smGeneratorGcNode);
  assert.equal(typeof globalThis.gc,"undefined","unflagged parent required");
  const response=JSON.parse(execFileSync(process.execPath,[...flags,entry],{
    input:JSON.stringify(input),stdio:"pipe",encoding:"utf8",timeout:15000,
    env:{...process.env,NODE_OPTIONS:""},
  }));
  const spec=profiles.get(row.path);
  assert.deepEqual(response,{profile,hash:row.sha256,modes:spec.modes.map(mode=>[mode,spec.collections,spec.collections])},row.path);
  return row.modes.length;
}

// The primary script has no probes. The second run records each request,
// the two recursive activations, and the read following each collection.
function captured(ctx,{path}) {
  const proto=new Script("Object.getPrototypeOf((function*(){}).prototype)").runInContext(ctx,{timeout:1000});
  let checks=0,requests=0,collections=0,active,closure,depthChecks=0;
  const results=new Set();
  proto.next=new Proxy(proto.next,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      assert.equal(checks,requests,path);
      if(requests===0) active=self;
      assert.equal(self,active,path);
      const record=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(record),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(record),["value","done"],path);
      assert.ok(!results.has(record),path);
      results.add(record);
      assert.equal(record.value,requests===10 ? undefined : requests,path);
      assert.equal(record.done,requests===10,path);
      requests++;
      return record;
    }
  });
  function captureStack() {
    for(const [k,name] of ["f1","f2"].entries()) {
      ctx[name]=new Proxy(ctx[name],{
        apply(fn,self,args) {
          assert.equal(requests,11,path);
          assert.equal(collections,0,path);
          assert.equal(checks,10,path);
          assert.equal(Math.floor(depthChecks/11),k,path);
          assert.deepEqual([...args],[10-depthChecks%11],path);
          depthChecks++;
          const value=Reflect.apply(fn,self,args);
          assert.equal(value,0,path);
          return value;
        }
      });
    }
  }
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.deepEqual([...args],[checks,checks],path);
      assert.equal(requests,Math.min(11,checks+1),path);
      assert.equal(collections,Math.max(0,checks-9),path);
      assert.equal(ctx.j,Math.min(10,checks+1),path);
      assert.equal(ctx.i,Math.min(9,checks),path);
      if(checks===0) {
        assert.equal(typeof ctx.foo,"function",path);
        closure=ctx.foo;
        captureStack();
      }
      assert.equal(ctx.foo,closure,path);
      checks++;
      return Reflect.apply(fn,self,args);
    }
  });
  return {
    before(i) {
      assert.equal(i,collections,path);
      assert.equal(checks,10+collections,path);
      assert.equal(depthChecks,22,path);
      assert.equal(ctx.foo,closure,path);
      collections++;
    },
    finish() {
      assert.equal(checks,13,path);
      assert.equal(requests,11,path);
      assert.equal(collections,3,path);
      assert.equal(ctx.foo,closure,path);
      assert.equal(ctx.i,9,path);
      assert.equal(ctx.j,10,path);
    }
  };
}

function run({row,source,scripts},mode,monitor,collect) {
  const spec=profiles.get(row.path);
  const ctx=scriptContext({codeGeneration:{strings:spec.strings,wasm:false}});
  for (const name of row.harness) {
    new Script(scripts[name],{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
  }
  const observer=monitor?spec.install(ctx,row):undefined;
  let completed=0;
  const bridge=new Script("(invoke => Object.freeze({gc(...args){return invoke(...args);}}))")
    .runInContext(ctx,{timeout:1000});
  Object.defineProperty(ctx,"$262",{value:bridge((...args)=>{
    assert.equal(args.length,0,row.path);
    assert.ok(completed<spec.collections,row.path);
    observer?.before(completed);
    collect();
    completed++;
  })});
  const raw=(mode==="strict"?'"use strict";\n':"")+source;
  const result=new Script(raw,{filename:row.path}).runInContext(ctx,{timeout:3000});
  assert.equal(result,undefined,row.path);
  assert.equal(completed,spec.collections,row.path);
  observer?.finish();
  return completed;
}

if (process.argv[1]===entry) {
  assert.equal(process.version,smGeneratorGcNode);
  assert.deepEqual(process.execArgv,flags);
  const input=JSON.parse(readFileSync(0,"utf8"));
  validate(input);
  const collect=globalThis.gc;
  assert.equal(typeof collect,"function");
  const modes=input.row.modes.map(mode=>[mode,run(input,mode,false,collect),run(input,mode,true,collect)]);
  console.log(JSON.stringify({profile:input.profile,hash:sha256(input.source),modes}));
}
