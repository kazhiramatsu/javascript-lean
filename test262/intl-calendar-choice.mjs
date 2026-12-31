import { observeZoneFailure } from "./intl-named-zone.mjs";
import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/canonicalize-calendar.js","19e98b3d98c293d7086a96a6ea6b008869ba7f2dc8b2b5e7d6aaab44373041b3"],
  ["test/intl402/DateTimeFormat/constructor-options-calendar-future-fallback.js","a2a89c3d7bdc3d007704baaf72f79bb2b04a7c979ac84dbf3f953e7e0c0d8ef5"],
  ["test/intl402/DateTimeFormat/constructor-options-calendar-islamic-fallback.js","f6915bf8ab652ce2602068df6abdc9dec319752724c664deb63e96eb3fb7da66"],
  ["test/intl402/DateTimeFormat/constructor-options-calendar-islamic-rgsa-ignored.js","cf9449a66a8b8cd2eaad2d4f9b4eef5a30ea856ffd6d1c85b3b04c3e0ce88058"],
  ["test/intl402/DateTimeFormat/prototype/resolvedOptions/calendar.js","336522e785a2e2be046dc465bca993dcd7e8fdc8629b3bd7869fc7870ac46f07"],
  ["test/intl402/DateTimeFormat/prototype/resolvedOptions/resolved-calendar-unicode-extensions-and-options.js","4b14aac2ae2ca1a8545996bf1ab468aa6377888f2ded0cd0f74fa2f7de5ab10b"]
]);
const [aliasCase,futureCase,fallbackCase,extraCase,listCase,overrideCase]=files.keys();
const profiles=new Map([
  [aliasCase,"intlCalendarChoice"],[listCase,"intlCalendarChoice"],
  [futureCase,"intlCalendarFuture"],[overrideCase,"intlCalendarOverride"],
  [fallbackCase,"intlCalendarFallback"],[extraCase,"intlCalendarExtra"],
]);
const future=["bangla","gujarati","kannada","marathi","odia","tamil","telugu","vikram"];
const names="buddhist chinese coptic dangi ethioaa ethiopic gregory hebrew indian islamic-civil islamic-tbla islamic-umalqura iso8601 japanese persian roc".split(" ");
const pairs=[["ethiopic-amete-alem","ethioaa"],["islamicc","islamic-civil"]];
const matrix=[
  ["iso8601","invalid","en-u-ca-iso8601","iso8601"],
  ["invalid","invalid2","en","gregory"],
  ["gregory","iso8601","en","iso8601"],
  ["iso8601","iso8601","en-u-ca-iso8601","iso8601"],
];
const fallbackText="'islamic' calendar option falls back to 'islamic-tbla' or is ignored";
const extraText="'islamic-rgsa' calendar option is ignored";
const badText="calendar ID is capital dotted I is not lowercased (first argument)";
const badID="\u0130SO8601";

export const intlCalendarChoiceSite=path=>files.has(path);
export const intlCalendarChoiceProfile=path=>profiles.get(path);
export function intlCalendarChoiceMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,profiles.get(path),path);
  const features=path===aliasCase||path===overrideCase?[]:["Intl.Era-monthcode"];
  const includes=path===futureCase?["temporalHelpers.js"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

export function intlCalendarChoiceMessage(path) {
  if(path===fallbackCase) return fallbackText;
  assert.equal(path,extraCase);
  return extraText+' Expected SameValue(«"islamic-rgsa"», «"gregory"») to be true';
}

// Confirm the locale-data projection in the second realm without
// observing extra calls in the original script's trace.
function preflight(ctx,path) {
  const check=(locale,calendar,tag,id)=>{
    const f=new ctx.Intl.DateTimeFormat(locale,calendar===undefined?undefined:{calendar});
    const out=f.resolvedOptions();
    assert.deepEqual([out.locale,out.calendar],[tag,id],path);
  };
  check("en",undefined,"en","gregory");
  switch(path) {
    case aliasCase:
      check("en","islamicc","en","islamic-civil");
      check("en-u-ca-islamicc",undefined,"en-u-ca-islamic-civil","islamic-civil");
      check("en","ISO8601","en","iso8601");
      break;
    case listCase:
      for(const x of names) check("en",x,"en",x);
      for(const [x,y] of pairs) check("en",x,"en",y);
      break;
    case futureCase:
      assert.deepEqual(Array.from(ctx.TemporalHelpers.NotYetSupportedCalendars),future,path);
      for(const x of future) {
        check("en",x,"en","gregory");
        check("en-u-ca-"+x,undefined,"en","gregory");
      }
      break;
    case overrideCase:
      for(const [e,x,tag,id] of matrix) check("en-u-ca-"+e,x,tag,id);
      break;
    case fallbackCase:
    case extraCase: {
      const x=path===fallbackCase?"islamic":"islamic-rgsa";
      check("en",x,"en",x);
      check("en-u-ca-"+x,undefined,"en-u-ca-"+x,x);
      assert.ok(ctx.Intl.supportedValuesOf("calendar").includes(x),path);
      break;
    }
  }
}

function instructions(path) {
  const events=[];
  let objects=0,results=0;
  const make=(locale,calendar)=>{
    events.push(["new",locale,calendar]);
    return objects++;
  };
  const record=object=>{
    events.push(["resolve",object]);
    return results++;
  };
  const read=(index,field,value)=>events.push(["read",index,field,value]);
  const same=(index,value,label)=>{
    read(index,"calendar",value);
    events.push(["sameValue",value,value,label]);
  };
  const contains=(index,value,array,label,ok=true)=>{
    read(index,"calendar",value);
    events.push(["includes",array,value,ok],["assert",ok,label]);
  };
  switch(path) {
    case aliasCase: {
      const fmt1=make("en","islamicc");
      same(record(fmt1),"islamic-civil","calendar ID is canonicalized (option)");
      make("en-u-ca-islamicc");
      same(record(fmt1),"islamic-civil","calendar ID is canonicalized (locale key)");
      same(record(make("en","ISO8601")),"iso8601","calendar ID is lowercased");
      events.push(["throws",badText],["new","en",badID],["RangeError"]);
      return [events,4];
    }
    case listCase:
      for(const x of names) same(record(make("en",x)),x,"Resolved calendar");
      for(const [x,y] of pairs) same(record(make("en",x)),y,"Resolved alias "+x);
      return [events,18];
    case futureCase:
      events.push(["roster"]);
      for(const x of future) {
        const label=x+" should fall back to an available calendar";
        contains(record(make("en",x)),"gregory",names,label);
        contains(record(make("en-u-ca-"+x)),"gregory",names,label);
      }
      return [events,16];
    case overrideCase:
      for(const [e,x,tag,id] of matrix) {
        const locale="en-u-ca-"+e;
        const i=record(make(locale,x));
        for(const [field,value] of [["locale",tag],["calendar",id]]) {
          read(i,field,value);
          events.push(["sameValue",value,value,"Resolved "+field+" for locale="+locale+" with calendar="+x]);
        }
      }
      return [events,8];
    case fallbackCase:
      read(record(make("en")),"calendar","gregory");
      contains(record(make("en","islamic")),"islamic",["islamic-tbla","gregory"],fallbackText,false);
      return [events,0];
    case extraCase: {
      const base=record(make("en"));
      read(base,"calendar","gregory");
      events.push(["notSameValue","gregory","islamic-rgsa","Precondition failed"]);
      read(record(make("en","islamic-rgsa")),"calendar","islamic-rgsa");
      read(base,"calendar","gregory");
      events.push(["sameValue","islamic-rgsa","gregory",extraText]);
      return [events,1];
    }
    default: assert.fail(path);
  }
}

function failAt(ctx,script,path,origin) {
  assert.throws(()=>script.runInContext(ctx,{timeout:3500}),e=>{
    assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
    assert.equal(e.constructor,ctx.Test262Error,path);
    assert.equal(e.message,intlCalendarChoiceMessage(path),path);
    if(origin) assert.equal(e,origin(),path);
    return true;
  },path);
}

function replay(ctx,script,path,negative) {
  preflight(ctx,path);
  const [events,total]=instructions(path),undo=[],DF=ctx.Intl.DateTimeFormat;
  const objects=[],records=[],bags=new Set();
  const take=(...event)=>assert.deepEqual(event,events[cursor++],path);
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let cursor=0,completed=0,origin,seenArray;
  try {
    if(path===futureCase) {
      const owner=ctx.TemporalHelpers,k="NotYetSupportedCalendars";
      const original=Object.getOwnPropertyDescriptor(owner,k);
      assert.deepEqual(Array.from(original.value),future,path);
      Object.defineProperty(owner,k,{configurable:true,enumerable:true,get() {
        assert.equal(this,owner,path);
        take("roster");
        return original.value;
      }});
      undo.unshift(()=>Object.defineProperty(owner,k,original));
    }
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      const values=Array.from(args);
      const [step,locale,calendar]=events[cursor]??[];
      assert.equal(step,"new",path);
      assert.equal(values.length,calendar===undefined?1:2,path);
      take("new",values[0],calendar);
      let bag;
      if(calendar!==undefined) {
        assert.ok(!bags.has(values[1]),path);
        bags.add(values[1]);
        bag=checkedDateOptions(ctx,path,values[1],{calendar});
        values[1]=bag.proxy;
      }
      assert.equal(locale,values[0],path);
      if(calendar===badID) {
        try { Reflect.construct(fn,values,target); }
        catch(e) {
          bag.at(2);
          assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
          assert.equal(e.constructor,ctx.RangeError,path);
          take("RangeError");
          throw e;
        }
        assert.fail("calendar grammar accepted capital dotted I "+path);
      }
      const out=Reflect.construct(fn,values,target);
      if(bag) bag.at(dateOptionKeys.length);
      assert.equal(Object.getPrototypeOf(out),DF.prototype,path);
      assert.ok(!objects.includes(out),path);
      objects.push(out);
      return out;
    }});
    hook(DF.prototype,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(args.length,0,path);
      take("resolve",objects.indexOf(self));
      const out=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(out),ctx.Object.prototype,path);
      assert.ok(!records.includes(out),path);
      const i=records.push(out)-1;
      return new Proxy(out,{get(o,k,r) {
        const val=Reflect.get(o,k,r);
        take("read",i,k,val);
        assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),
          {value:val,writable:true,enumerable:true,configurable:true},path);
        return val;
      }});
    }});
    if(path===futureCase||path===fallbackCase) {
      hook(ctx.Array.prototype,"includes",{apply(fn,self,args) {
        assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
        if(seenArray) assert.equal(self,seenArray,path);
        else seenArray=self;
        assert.equal(args.length,1,path);
        const result=Reflect.apply(fn,self,args);
        take("includes",Array.from(self),args[0],result);
        return result;
      }});
    }
    function monitor(key) {
      return {apply(fn,self,args) {
        if(key!=="assert") assert.equal(self,ctx.assert,path);
        if(key==="throws") {
          assert.equal(args.length,3,path);
          assert.equal(args[0],ctx.RangeError,path);
          assert.equal(typeof args[1],"function",path);
          take("throws",args[2]);
        } else take(key,...args);
        try {
          const result=Reflect.apply(fn,self,args);
          completed++;
          return result;
        } catch(e) {
          origin=e;
          throw e;
        }
      }};
    }
    for(const key of ["sameValue","notSameValue","throws"]) hook(ctx.assert,key,monitor(key));
    if(path===futureCase||path===fallbackCase) hook(ctx,"assert",monitor("assert"));
    if(negative) failAt(ctx,script,path,()=>origin);
    else assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    assert.deepEqual([cursor,completed],[events.length,total],path);
    return completed;
  } finally {
    for(const f of undo) f();
  }
}

// Called in a fresh instrumented realm after the unmodified positive pass.
export function observeIntlCalendarChoice(row,script,ctx) {
  const {path}=row;
  intlCalendarChoiceMetadata(row,profiles.get(path));
  assert.ok(path!==fallbackCase&&path!==extraCase,path);
  return replay(ctx,script,path,false);
}

export function observeIntlCalendarChoiceFailure(row,script,fresh) {
  const {path}=row;
  intlCalendarChoiceMetadata(row,profiles.get(path));
  assert.ok(path===fallbackCase||path===extraCase,path);
  const raw=fresh();
  failAt(raw,script,path);
  const ctx=fresh();
  assert.notEqual(raw,ctx,path);
  replay(ctx,script,path,true);
  return 1;
}

export function checkIntlCalendarFailure(row,source,harness) {
  return observeZoneFailure(row,source,harness,observeIntlCalendarChoiceFailure);
}
