import assert from "node:assert/strict";
import { sha256 } from "./inventory.mjs";
import { makeObserver } from "./try-flow.mjs";
import { requireAssertionHelpers } from "./harness-self.mjs";

const cases = new Map([
  ["test/harness/decimalToHexString.js",{"sha256":"43a4643ac529f82514431ae5c48ebb331e34f0915963ebc4228f8f8fd97f8c7d","kind":"hex","probes":12,"profile":"harnessFactsHex"}],
  ["test/harness/nans.js",{"sha256":"02c062831f132e4f9a266d7581d3ffeaf4f01b59071edca18156c3e49e304aaf","kind":"nans","probes":9,"profile":"harnessFactsNaN"}],
  ["test/harness/tcoHelper.js",{"sha256":"17cbfeffbd1958fff4afb615b5da766b30028da9b545bca76ca0765c655af68c","kind":"limit","probes":1,"profile":"harnessFactsLimit"}],
  ["test/harness/testIntl-getLocaleBaseName.js",{"sha256":"988546f581eda281296fb5eafeece040d43d1127f504ccf4633d67c79e0abd80","kind":"locale","probes":8,"profile":"harnessFactsLocale"}],
]);

const helpers = {
  hex:["decimalToHexString.js","bc8786436987220b53cbc28443697f1fb61d5818fbf4f0741fd80a736d1d4ff5"],
  nans:["nans.js","cfc08a1415d798879d544b58e11bee1e368f7ca52e1bbf3652c77737050bc90d"],
  limit:["tcoHelper.js","a533b07378e41044c98199e250e1c78a28610a783ad0814cb467e9ea2f5de8fa"],
  locale:["testIntl.js","59e38bb88aef3e5135055e3abe85c136d01254e002bb21ad320791b2fb2b0009"]
};
export const factIncludes = path => [helpers[cases.get(path).kind][0]];
export function requireFactHelpers(harness,path) {
  requireAssertionHelpers(harness);
  const [name,digest]=helpers[cases.get(path).kind];
  assert.equal(sha256(harness.get(name)),digest,path);
}

function prepare(ctx,{path},_mode,{kind,probes}) {
  if (kind === "nans") {
    assert.equal(ctx.NaNs.length,probes,path);
    for(let i=0;i<probes;i++) assert.ok(Number.isNaN(ctx.NaNs[i]),path);
  } else if (kind === "limit") {
    assert.equal(ctx.$MAX_ITERATIONS,100000,path);
  }
  return result => {
    assert.equal(result,undefined,path);
    if (kind === "nans") assert.equal(ctx.i,probes,path);
  };
}

const pick = kind => makeObserver(new Map([...cases].filter(([,spec]) => spec.kind === kind)),prepare);
export const harnessFactsHex = pick("hex");
export const harnessFactsNaN = pick("nans");
export const harnessFactsLimit = pick("limit");
export const harnessFactsLocale = pick("locale");

const locales = [
  ["fr","fr","language"],
  ["zh-Hans","zh-Hans","language, script"],
  ["en-us","en-us","language, region"],
  ["ru-Cyrl-BY","ru-Cyrl-BY","language, script, region"],
  ["fr-u-co-phonebk","fr","language, extension"],
  ["zh-Hans-u-co-phonebk","zh-Hans","language, script, extension"],
  ["en-us-u-co-phonebk","en-us","language, region, extension"],
  ["ru-Cyrl-BY-u-co-phonebk","ru-Cyrl-BY","language, script, region, extension"],
];
const numbers=[-1,0.5,1,100,65535,65536];
const spellings=["FFFFFFFF","0000","0001","0064","FFFF","10000"];
const octets=["%FF","%00","%01","%64","%FF","%00"];

function intercept(target,name,apply) {
  const descriptor = Object.getOwnPropertyDescriptor(target,name);
  assert.equal(descriptor.writable,true,name);
  Object.defineProperty(target,name,{...descriptor,value:new Proxy(descriptor.value,{apply})});
  return () => Object.defineProperty(target,name,descriptor);
}

export function traceHarnessFacts(ctx,script,path) {
  const spec=cases.get(path), {kind,probes}=spec;
  const finish=prepare(ctx,{path},null,spec);
  const restore=[],calls=[],checks=[];
  const watch=(obj,name)=>restore.push(intercept(obj,name,(fn,self,args)=>{
    assert.equal(args.length,1,path);
    const value=Reflect.apply(fn,self,args);
    calls.push([name,args[0],value]);
    return value;
  }));
  try {
    restore.push(intercept(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(self,ctx.assert,path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      checks.push([...args]);
      return result;
    }));
    if(kind==="nans") watch(ctx.Number,"isNaN");
    if(kind==="hex") {
      watch(ctx,"decimalToHexString");
      watch(ctx,"decimalToPercentHexString");
    }
    if(kind==="locale") watch(ctx,"getLocaleBaseName");
    finish(script.runInContext(ctx,{timeout:1000}));
  } finally {
    for(const undo of restore.reverse()) undo();
  }
  assert.equal(checks.length,probes,path);
  switch(kind) {
    case "limit":
      assert.deepEqual(calls,[],path);
      assert.deepEqual(checks,[[100000,100000]],path);
      break;
    case "nans":
      assert.deepEqual(calls,Array.from({length:9},()=>["isNaN",NaN,true]),path);
      assert.deepEqual(checks,Array.from({length:9},(_,i)=>[true,true,"index: "+i]),path);
      break;
    case "hex":
      assert.deepEqual(calls,[...numbers.map((x,i)=>["decimalToHexString",x,spellings[i]]),
        ...numbers.map((x,i)=>["decimalToPercentHexString",x,octets[i]])],path);
      assert.deepEqual(checks,[...spellings,...octets].map(s=>[s,s]),path);
      break;
    case "locale":
      assert.deepEqual(calls,locales.map(([x,s])=>["getLocaleBaseName",x,s]),path);
      assert.deepEqual(checks,locales.map(([,s,label])=>[s,s,label]),path);
      break;
    default: assert.fail(path);
  }
}
