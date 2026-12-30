import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

const target="test/intl402/Intl/supportedValuesOf/calendars-required-by-intl-era-monthcode.js";
const digest="19a58d17a8953e228a10e28e0da5bc3f80c52ea662151650f71667efa13a9616";
// https://tc39.es/proposal-intl-era-monthcode/#table-calendar-types
const raw="buddhist chinese coptic dangi ethioaa ethiopic ethiopic-amete-alem gregory hebrew indian islamic-civil islamic-tbla islamic-umalqura islamicc iso8601 japanese persian roc".split(" ");
const alias=new Map([["ethiopic-amete-alem","ethioaa"],["islamicc","islamic-civil"]]);
const proposal=raw.filter(name=>!alias.has(name));
const deployed=[...proposal,"islamic","islamic-rgsa"].sort();
const hint="only the required calendars are supported";
const message="Actual ["+deployed.join(", ")+"] and expected ["+proposal.join(", ")+
  "] should have the same contents. "+hint;

export function catalogEraMetadata(row,profile="intlCatalogEra") {
  assert.equal(row.path,target);
  assert.equal(profile,"intlCatalogEra",target);
  assert.equal(row.sha256,digest,target);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl-enumeration","Intl.Era-monthcode"],[],["assert.js","sta.js"],
      ["sloppy","strict"]],target);
}

export function catalogEraMessage(path) {
  assert.equal(path,target);
  return message;
}

function check(ctx,script) {
  const proto=ctx.Test262Error.prototype;
  assert.throws(()=>script.runInContext(ctx,{timeout:2000}),
    e=>Object.getPrototypeOf(e)===proto && e.message===message,target);
}

function observe(ctx,script) {
  const patch=[];
  function watch(object,key,apply) {
    const d=Object.getOwnPropertyDescriptor(object,key);
    Object.defineProperty(object,key,{...d,value:new Proxy(d.value,{apply})});
    patch.unshift(()=>Object.defineProperty(object,key,d));
  }
  const events=[];
  let list,copy,actual;
  function content(arr,want) {
    assert.ok(Array.isArray(arr),target);
    assert.equal(Object.getPrototypeOf(arr),ctx.Array.prototype,target);
    assert.deepEqual(Array.from(arr),want,target);
  }
  try {
    watch(ctx.Array.prototype,"slice",(fn,self,args)=>{
      assert.deepEqual(Array.from(args),[0],target);
      list=self;
      content(list,proposal);
      copy=Reflect.apply(fn,self,args);
      assert.notEqual(copy,list,target);
      content(copy,proposal);
      events.push("slice");
      return copy;
    });
    watch(ctx.Array.prototype,"sort",(fn,self,args)=>{
      assert.equal(self,copy,target);
      assert.equal(args.length,0,target);
      const sorted=Reflect.apply(fn,self,args);
      assert.equal(sorted,copy,target);
      content(sorted,proposal);
      events.push("sort");
      return sorted;
    });
    watch(ctx.Intl,"supportedValuesOf",(fn,self,args)=>{
      assert.equal(self,ctx.Intl,target);
      assert.deepEqual(Array.from(args),["calendar"],target);
      actual=Reflect.apply(fn,self,args);
      assert.ok(actual!==list && actual!==copy,target);
      content(actual,deployed);
      events.push("lookup");
      return actual;
    });
    watch(ctx.assert,"compareArray",(fn,self,args)=>{
      assert.equal(self,ctx.assert,target);
      assert.equal(args.length,3,target);
      if(!actual) {
        assert.equal(args[0],list,target);
        assert.equal(args[1],copy,target);
        assert.equal(args[2],"requiredCalendars is sorted",target);
        const completed=Reflect.apply(fn,self,args);
        events.push("ordered");
        return completed;
      }
      assert.equal(args[0],actual,target);
      assert.equal(args[1],list,target);
      assert.equal(args[2],hint,target);
      content(list,proposal);
      content(actual,deployed);
      events.push("length");
      return Reflect.apply(fn,self,args);
    });
    check(ctx,script);
    assert.deepEqual(events,["slice","sort","ordered","lookup","length"],target);
  } finally {
    for(const reset of patch) reset();
  }
}

export function observeCatalogEraDifference(row,source,harness,mode) {
  catalogEraMetadata(row);
  assert.equal(sha256(source),digest,target);
  assert.ok(row.modes.includes(mode),target);
  const directive=mode==="strict"?'"use strict";\n':"";
  const script=new Script(directive+source,{filename:target});
  function fresh() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const name of row.harness)
      new Script(harness.get(name),{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  check(fresh(),script);
  observe(fresh(),script);
  const ctx=fresh();
  const native=new Script(directive+'Intl.supportedValuesOf("calendar")')
    .runInContext(ctx,{timeout:1200});
  assert.deepEqual(Array.from(native),deployed,target);
  for(const x of raw) {
    const y=new ctx.Intl.Locale("und",{calendar:x}).calendar;
    assert.equal(y,alias.get(x)??x,target+": "+x);
  }
  return 1;
}
