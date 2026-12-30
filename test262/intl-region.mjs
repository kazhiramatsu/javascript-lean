// Candidate selection is a data guard. The script under observation
// chooses its own candidate and must perform exactly the predicted
// reference, fallback and subject calls, in that order.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { isDeepStrictEqual } from "node:util";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const root="test/intl402/Locale/prototype/";
const hashes=new Map([
  ["getCalendars/likely-subtags-region.js","2a1e27d4df1d5e26f71483130d14e818fe963b009c94719d3858c8233d0623e5"],
  ["getCalendars/region-override.js","f8fb896aac15ccfaac09c66e224859d84d4a80f5ab8e7c00b9e86e8341784cb5"],
  ["getCalendars/region-priority.js","4c68c9a62d5ea22c829eaa76348e82a9fe5934edd1ff792797c8555ed1dcc832"],
  ["getCalendars/subdivision-region.js","2015c7ea6e1b1468a3d0897b1187a3da5ac7519ec79bb8a1618becfb9a88eb53"],
  ["getHourCycles/language-priority.js","491ac894ab3dd2f442b63a4d36bc74906768f8fe0292a2b97fda10fa2a787bd8"],
  ["getHourCycles/likely-subtags-region.js","4abad5f1e6a23c03b7687ca8fb6466be6514a6f9a03231da6fc6c6c068b71cb8"],
  ["getHourCycles/region-override.js","f8ba94a5472a3ed134915be3893c2cf4538cde813795f6750c78da029368bb1f"],
  ["getHourCycles/region-priority.js","9d49da1acfee4a7fc86ad72a562e583ac9f9bf089bec7ae3e593d73e10afdb45"],
  ["getHourCycles/subdivision-region.js","97664a5ba052bc6d39e1fa1a6189c06447e34c5235710ff91d01ba156e20112d"],
  ["getWeekInfo/likely-subtags-region.js","d0303e17310c4527d01dc7857cc365f3d41ec6ab4f7e190f8d8aa61deabbc904"],
  ["getWeekInfo/region-override.js","d21ce0426c6d0a975b41d3dab0617d25f3a339e148591426fb8e799b9ccbc4c8"],
  ["getWeekInfo/region-priority.js","f5012b67f0839c3c02b2aca2c8246cc14e275fa0b6aecf51317fe6b5d434f3fc"],
  ["getWeekInfo/subdivision-region.js","2aff1e816d23f82c2bf7147c565137fc8aa759d6d9e5de8e0684f8c136f527a4"],
]);

const day="getWeekInfo", hours="getHourCycles", cal="getCalendars";
const likely="likely-subtags-region.js", override="region-override.js",
      sub="subdivision-region.js", levels="region-priority.js", languages="language-priority.js";
const overrides={
  [cal]:["TH","JP","IN","IR"],[hours]:["GB","DE","FR"],[day]:["DE","IN","IR","AF"]
};
const subdivisions={
  [cal]:["th10","jp13","inka","irthr"],[hours]:["gbeng","fridf","debe"],[day]:["inka","irthr","afgh"]
};

export function regionInfoSite(path) {
  return path.startsWith(root) && hashes.has(path.slice(root.length));
}

function plan(path) {
  assert.ok(path.startsWith(root),path);
  const key=path.slice(root.length);
  assert.ok(hashes.has(key),path);
  const [method,suite]=key.split("/");
  return {method,suite,hash:hashes.get(key)};
}

export function regionInfoDifference(path) {
  return path===root+hours+"/"+levels || path===root+hours+"/"+sub;
}

export function intlRegionMetadata(row,profile="intlRegion") {
  const {path}=row;
  const {hash}=plan(path);
  assert.equal(profile,"intlRegion",path);
  assert.equal(row.sha256,hash,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale","Intl.Locale-info"],[],
      ["assert.js","sta.js"],["sloppy","strict"]],path);
}

function read(ctx,path,method,v) {
  const array=method===day ? v.weekend : v;
  assert.equal(Object.getPrototypeOf(array),ctx.Array.prototype,path);
  assert.ok(Array.isArray(array) && array.length>0,path);
  const a=Array.from(array);
  if (method===day) {
    assert.equal(Object.getPrototypeOf(v),ctx.Object.prototype,path);
    const valid=x=>Number.isInteger(x) && x>=1 && x<=7;
    assert.ok(valid(v.firstDay) && a.every(valid),path);
    assert.deepEqual(a,Array.from(new Set(a)).sort(),path);
    return [v.firstDay,...a];
  }
  assert.ok(a.every(s=>typeof s==="string" && s.length>0),path);
  if (method===hours) assert.ok(a.every(s=>["h11","h12","h23","h24"].includes(s)),path);
  return a;
}

function priority(method) {
  const time=method===hours, lang=time?"en":"fa";
  const r=time?"US":"JP", x=time?"gbeng":"inka", ext=time?"GB":"IN";
  const rg=time?"GB":method===day?"AF":"TH";
  const plain=lang+"-"+r;
  return [
    [plain+"-u-sd-"+x+"-rg-"+rg.toLowerCase()+"zzzz",lang+"-"+rg],
    [plain+"-u-sd-"+x,plain],
    [lang+"-u-sd-"+x,lang+"-"+ext],
    [lang,time?"en-US":"fa-IR"],
    ["eo","eo-001"],
  ];
}

function rows(Locale,path,method,suite) {
  if (suite===override) return overrides[method].map(r=>[
    "en-"+r,"en-US","en-US-u-rg-"+r.toLowerCase()+"zzzz"]);
  if (suite===sub) {
    const english=new Locale("en").maximize();
    assert.equal(english.region,"US",path);
    return subdivisions[method].map(x=>[
      "en-"+x.slice(0,2).toUpperCase(),english.toString(),"en-u-sd-"+x]);
  }
  assert.equal(suite,likely,path);
  const refs=method===hours?["am-ET","bn-BD","el-GR","fil-PH","hi-IN","ko-KR","ms-MY","ur-PK"]:
    ["th-TH","fa-IR","ja-JP","sa-IN","ps-AF"];
  return refs.map(ref=>{
    const [l,r]=ref.split("-");
    assert.equal(new Locale(l).maximize().region,r,path);
    return [ref,l+"-001",l];
  });
}

function schedule(ctx,path) {
  const {method,suite}=plan(path);
  const Locale=ctx.Intl.Locale, calls=[];
  const value=tag=>read(ctx,path,method,new Locale(tag)[method]());
  const expect=(tag,v)=>calls.push([new Locale(tag).toString(),v]);
  const changed=regionInfoDifference(path);
  if (changed) {
    assert.deepEqual(value("en-GB"),["h23"],path);
    assert.deepEqual(value("en-US"),["h12"],path);
  }
  if (suite===languages) {
    const a=value("und-CA"), b=value("fr-CA"), c=value("en-CA");
    assert.equal(a[0],"h12",path);
    assert.equal(b[0],"h23",path);
    expect("und-CA",a);
    expect("fr-CA",b);
    expect("en-CA",c);
    return calls;
  }
  if (suite===levels) {
    const ps=priority(method);
    const records=ps.map(([tag,ref])=>{
      if (tag==="en" || tag==="fa" || tag==="eo")
        assert.equal(new Locale(tag).maximize().region,ref.split("-")[1],path);
      return {tag,ref,result:value(ref)};
    });
    for (let i=1;i<records.length;i++) {
      const a=records[i-1], b=records[i];
      assert.notDeepEqual(a.result,b.result,path);
      expect(a.ref,a.result);
      expect(b.ref,b.result);
    }
    for (const {tag,ref,result} of records) {
      const fails=changed && tag==="en-u-sd-gbeng";
      expect(tag,fails?["h12"]:result);
      expect(ref,result);
      if (fails) break;
    }
    return calls;
  }
  for (const [ref,control,tag] of rows(Locale,path,method,suite)) {
    const expected=value(ref), baseline=value(control);
    expect(ref,expected);
    expect(control,baseline);
    if (isDeepStrictEqual(expected,baseline)) continue;
    // afgh is structurally valid but not a registered subdivision.
    if (method===day) assert.notEqual(tag,"en-u-sd-afgh",path);
    if (changed) assert.equal(tag,"en-u-sd-gbeng",path);
    expect(tag,changed?["h12"]:expected);
    return calls;
  }
  assert.fail("No discriminating data for "+path);
}

export function preflightIntlRegion(ctx,path) {
  return schedule(ctx,path).length;
}

export function intlRegionMessage(path) {
  assert.ok(regionInfoDifference(path),path);
  const {suite}=plan(path);
  return 'Actual [h12] and expected [h23] should have the same contents. '+
    'getHourCycles() for "en-u-sd-gbeng" should '+
    (suite===levels?'use the "sd" subdivision, like "en-GB"':
      "equal getHourCycles() for the subdivision's region");
}

function expectFailure(ctx,script,path) {
  const proto=ctx.Test262Error.prototype;
  const first=intlRegionMessage(path);
  assert.throws(()=>script.runInContext(ctx,{timeout:1800}),
    e=>Object.getPrototypeOf(e)===proto && e.message===first,path);
}

// All reference reads are complete before instrumentation. Calls in
// the original source are recorded with the unaltered native receiver.
function observe(ctx,script,path,changed) {
  assert.equal(changed,regionInfoDifference(path),path);
  const want=schedule(ctx,path);
  const {method}=plan(path);
  const proto=ctx.Intl.Locale.prototype;
  const desc=Object.getOwnPropertyDescriptor(proto,method);
  const actual=[], seen=new Set();
  const wrapper=new Proxy(desc.value,{
    apply(fn,self,args) {
      assert.equal(args.length,0,path);
      assert.equal(Object.getPrototypeOf(self),proto,path);
      const result=Reflect.apply(fn,self,args);
      assert.ok(!seen.has(result),path);
      seen.add(result);
      actual.push([proto.toString.call(self),read(ctx,path,method,result)]);
      return result;
    }
  });
  try {
    Object.defineProperty(proto,method,{...desc,value:wrapper});
    if (changed) expectFailure(ctx,script,path);
    else assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
    assert.deepEqual(actual,want,path);
    return actual;
  } finally {
    Object.defineProperty(proto,method,desc);
  }
}

export function traceIntlRegion(ctx,script,path) {
  return observe(ctx,script,path,false).length;
}

// A corrected engine, a different data set, an earlier assertion or
// a missing method all invalidate this diagnosis.
export function observeIntlRegionDifference(row,source,harness,mode) {
  const {path}=row;
  intlRegionMetadata(row);
  assert.ok(regionInfoDifference(path),path);
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const directive=mode==="strict"?'"use strict";\n':"";
  const script=new Script(directive+source,{filename:path});
  function fresh() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const name of row.harness)
      new Script(harness.get(name),{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  expectFailure(fresh(),script,path);
  const trace=observe(fresh(),script,path,true);
  const minimal=directive+'["en-u-sd-gbeng","en-GB","en-US"].map(t => new Intl.Locale(t).getHourCycles())';
  const result=new Script(minimal,{filename:"intl-sd-comparison.js"}).runInContext(fresh(),{timeout:1000});
  const probe=Array.from(result,a=>Array.from(a));
  assert.deepEqual(probe,[["h12"],["h23"],["h12"]],path);
  assert.deepEqual(trace.filter(([tag])=>tag==="en-u-sd-gbeng"),
    [["en-u-sd-gbeng",probe[0]]],path);
  assert.ok(trace.some(([tag,output])=>tag==="en-GB" && isDeepStrictEqual(output,probe[1])),path);
  return 1;
}
