import assert from "node:assert/strict";

const languages = ["ar","de","en","ja","ko","sv","tr","zh"];
const both = items => items.flatMap(x => [x,x]);
const shape = "intlLocaleInfo";
const data = shape + "Data";
const compare = shape + "Compare";
const plans = {
  "getCalendars/output-array.js": [shape,["en","en"]],
  "getCollations/output-array-sorted.js": [shape,both(languages)],
  "getCollations/output-array-values.js": [data,languages],
  "getCollations/output-array.js": [shape,languages],
  "getHourCycles/output-array-values.js": [shape,["en"]],
  "getHourCycles/output-array.js": [shape,["en"]],
  "getNumberingSystems/output-array.js": [shape,["en"]],
  "getTextInfo/output-object.js": [shape,["en"]],
  "getTimeZones/output-array-sorted.js": [compare,["en-US"]],
  "getTimeZones/output-array-undefined.js": [shape,["en"]],
  "getTimeZones/output-array.js": [data,["en-US","en-US"]],
  "getWeekInfo/output-object.js": [shape,["en"]],
};

export function localeInfoSite(path) {
  const key = path.replace(/^test\/intl402\/Locale\/prototype\//,"");
  if (path === key || !Object.hasOwn(plans,key)) return;
  const [profile,tags] = plans[key];
  return {method:key.split("/")[0],profile,tags};
}

function plan(path) {
  const p = localeInfoSite(path);
  assert.ok(p,path);
  return p;
}

export function localeInfoMetadata(row,profile) {
  const p = plan(row.path);
  assert.equal(profile,p.profile,row.path);
  const features = ["Intl.Locale","Intl.Locale-info"];
  if (row.path.endsWith("output-array-values.js")) features.push("Array.prototype.includes");
  const includes = profile === compare ? ["compareArray.js"] : [];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,includes,["assert.js","sta.js",...includes],["sloppy","strict"]],row.path);
}

function inspect(ctx,p,tag,value,path) {
  if (p.method === "getTimeZones" && tag === "en") {
    assert.equal(value,undefined,path);
    return;
  }
  if (p.method === "getTextInfo" || p.method === "getWeekInfo") {
    assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
    return;
  }
  assert.equal(Array.isArray(value),true,path);
  assert.equal(Object.getPrototypeOf(value),ctx.Array.prototype,path);
  const entries = Array.from(value);
  assert.equal(entries.length,value.length,path);
  assert.ok(entries.every(item => typeof item === "string"),path);
  if (p.profile === data || p.method === "getCalendars" || p.method === "getHourCycles")
    assert.ok(entries.length > 0,path);
  if (p.method === "getNumberingSystems") assert.equal(entries.length,1,path);
  if (p.method === "getHourCycles")
    assert.ok(entries.every(item => ["h11","h12","h23","h24"].includes(item)),path);
  if (p.method === "getCollations") {
    assert.ok(!entries.includes("standard") && !entries.includes("search"),path);
  }
  if (p.method === "getTimeZones" || p.method === "getCollations")
    assert.deepEqual(entries,entries.slice().sort(),path);
  return entries;
}

// Run before the unmodified script. Only the two nonempty profiles
// require additional locale-data facts beyond the standard.
export function preflightIntlLocaleInfo(ctx,path) {
  const p = plan(path);
  const d = Object.getOwnPropertyDescriptor(ctx.Intl.Locale.prototype,p.method);
  assert.deepEqual([typeof d.value,d.value.name,d.value.length,d.writable,d.enumerable,d.configurable],
    ["function",p.method,0,true,false,true],path);
  return p.tags.map(tag =>
    inspect(ctx,p,tag,Reflect.apply(d.value,new ctx.Intl.Locale(tag),[]),path));
}

// A distinct fresh realm. Check calls, internal brands, result shapes,
// single and repeated accesses, and reference freshness.
export function traceIntlLocaleInfo(ctx,script,path) {
  const p = plan(path);
  const entries = preflightIntlLocaleInfo(ctx,path);
  const Locale = ctx.Intl.Locale;
  const proto = Locale.prototype;
  const desc = Object.getOwnPropertyDescriptor(proto,p.method);
  const seen = new Set();
  let initialized, count = 0;
  const wrapper = new Proxy(Locale,{
    construct(fn,args,target) {
      assert.equal(target,wrapper,path);
      assert.equal(initialized,undefined,path);
      assert.deepEqual(Array.from(args),[p.tags[count]],path);
      initialized = Reflect.construct(fn,args,fn);
      return initialized;
    }
  });
  ctx.Intl.Locale = wrapper;
  try {
    Object.defineProperty(proto,p.method,{...desc,value:new Proxy(desc.value,{
      apply(fn,self,args) {
        assert.ok(count < p.tags.length,path);
        assert.ok(initialized && self === initialized,path);
        assert.equal(args.length,0,path);
        const item = Reflect.apply(fn,self,args);
        if (item !== undefined) {
          assert.ok(!seen.has(item),path);
          seen.add(item);
        }
        assert.deepEqual(inspect(ctx,p,p.tags[count],item,path),entries[count],path);
        initialized = undefined;
        count++;
        return item;
      }
    })});
    assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
    assert.equal(count,p.tags.length,path);
    assert.equal(initialized,undefined,path);
    return entries;
  } finally {
    Object.defineProperty(proto,p.method,desc);
    ctx.Intl.Locale = Locale;
  }
}
