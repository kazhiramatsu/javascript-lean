import assert from "node:assert/strict";
import { Script } from "node:vm";
import { verifyDate } from "./temporal-merge.mjs";
import { monthCatalogue } from "./temporal-month-reference.mjs";

const shape = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|PlainMonthDay|ZonedDateTime)\/from\/calendar-invalid-era(-case-sensitive|-empty-string|-with-era-year)?\.js$/;
export function eraValidationSite(path) {
  const hit = shape.exec(path);
  if (!hit) return;
  const [,family,suffix] = hit;
  const mixed = suffix==="-case-sensitive", empty = suffix==="-empty-string";
  if (!mixed && !empty && (family==="PlainMonthDay" || family==="PlainYearMonth")) return;
  const features = mixed || empty ? ["Temporal","Intl.Era-monthcode"] : ["Temporal"];
  return {profile:"temporalEraValidation",family,mixed,empty,year:suffix!=="-with-era-year",features};
}

function convert(calendar,era) {
  if (era==="bh" || era==="bc" || era==="bce") return 0;
  if (era==="aa" && calendar==="ethiopic") return 1-5500;
  if (era==="reiwa") return 2019;
  return 1;
}

// Replay in a second realm. Follow the order of throws, lower-case calls,
// object construction and assertions, then compare with the lexical arrays.
export function observeEraValidation(row,script,ctx) {
  const {path} = row, {family,mixed,empty,year} = eraValidationSite(path);
  const C = ctx.Temporal[family], reason = empty?ctx.TypeError:ctx.RangeError;
  const zone = family==="ZonedDateTime"?{timeZone:"UTC"}:{};
  const day = family==="PlainYearMonth"?{}:{day:1};
  const time = family.endsWith("DateTime")?{hour:12,minute:34}:{};
  const md = family==="PlainMonthDay", seen = new Set(), undo = [];
  const errors = [], passes = [], lower = [];
  const fresh = (obj,proto)=>{
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.ok(!seen.has(obj),path);
    seen.add(obj);
    return obj;
  };
  function watch(obj,key,apply) {
    const old = Object.getOwnPropertyDescriptor(obj,key);
    Object.defineProperty(obj,key,{...old,value:new Proxy(old.value,{apply})});
    undo.push(()=>Object.defineProperty(obj,key,old));
  }
  const prior = () => errors.at(-1);
  let active = false, thrown, output, started = false;
  try {
    if (mixed) watch(ctx.String.prototype,"toLowerCase",(fn,self,args)=>{
      assert.ok(!active && prior(),path);
      assert.equal(self,prior().era,path);
      assert.equal(args.length,0,path);
      assert.equal(lower.length,passes.length*2+Number(!!output),path);
      const result = Reflect.apply(fn,self,args);
      assert.notEqual(result,self,path);
      assert.equal(result,self.toLowerCase(),path);
      lower.push(result);
      return result;
    });
    watch(C,"from",(fn,self,args)=>{
      assert.equal(self,C,path);
      assert.equal(args.length,1,path);
      assert.ok(!thrown && !output,path);
      const bag = fresh(args[0],ctx.Object.prototype);
      const {calendar,era} = bag;
      const wanted = mixed ? {calendar,era,eraYear:1,month:1,...day,...zone}
        : empty ? {year:2000,month:1,...day,era:"",...zone,calendar}
        : {...(year?{year:2025}:{}),month:1,...day,...time,...zone,era:"xyz",eraYear:2025,calendar};
      assert.deepEqual(Reflect.ownKeys(bag),Object.keys(wanted),path);
      assert.deepEqual({...bag},wanted,path);
      if (active) {
        assert.ok(mixed ? errors.length===passes.length : !started,path);
        try { Reflect.apply(fn,self,args); }
        catch (error) {
          thrown = fresh(error,reason.prototype);
          assert.equal(thrown.constructor,reason,path);
          errors.push({calendar,era});
          throw error;
        }
        assert.fail(path);
      }
      started = true;
      if (mixed) {
        assert.equal(errors.length,passes.length+1,path);
        assert.equal(calendar,prior().calendar,path);
        assert.equal(lower.length,passes.length*2+1,path);
        assert.equal(era,lower.at(-1),path);
      } else assert.ok(["chinese","dangi"].includes(calendar),path);
      const value = fresh(Reflect.apply(fn,self,args),C.prototype);
      assert.ok(value instanceof C,path);
      assert.deepEqual([value.calendarId,value.monthCode],[calendar,"M01"],path);
      if (family!=="PlainYearMonth") assert.equal(value.day,1,path);
      if (md) {
        const ref = monthCatalogue(calendar).reference("M01",1);
        assert.equal(value.toString({calendarName:"always"}).slice(0,10),ref,path);
      } else {
        assert.equal(value.month,1,path);
        assert.equal(value.year,mixed?convert(calendar,era):bag.year,path);
        verifyDate(value,family,calendar,path,mixed || empty);
      }
      output = {calendar,era};
      return value;
    });
    watch(ctx.assert,"throws",(fn,self,args)=>{
      assert.equal(self,ctx.assert,path);
      const [ctor,callback,message] = args;
      assert.ok(!active && !output && !thrown && args.length===3,path);
      assert.equal(ctor,reason,path);
      active = true;
      const result = Reflect.apply(fn,self,[ctor,()=>{
        try { callback(); }
        catch (error) {
          assert.equal(error,thrown,path);
          throw error;
        }
      },message]);
      assert.ok(thrown,path);
      const {calendar,era} = prior();
      const label = mixed ? "'"+era+"' is not a recognized era in calendar '"+calendar+"'" :
        (empty?"missing eraYear with era present":"xyz is not a valid era")+" in calendar "+calendar;
      assert.equal(message,label,path);
      active = false;
      thrown = undefined;
      return result;
    });
    watch(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(self,ctx.assert,path);
      assert.ok(!active && output,path);
      const {calendar,era} = output;
      if (mixed) assert.equal(lower.length,2*(passes.length+1),path);
      const label = mixed ? "'"+era+"' is an era in calendar '"+calendar+"'" :
        "era should be ignored for calendar "+calendar;
      assert.deepEqual(Array.from(args),[true,true,label],path);
      passes.push(output);
      output = undefined;
      return Reflect.apply(fn,self,args);
    });
    assert.equal(script.runInContext(ctx,{timeout:6500}),undefined,path);
    assert.ok(!active && !output && !thrown,path);
    const list = id => {
      const xs = fresh(new Script(id).runInContext(ctx,{timeout:1000}),ctx.Array.prototype);
      assert.deepEqual(Reflect.ownKeys(xs),[...Array.from(xs.keys(),String),"length"],path);
      return Array.from(xs);
    };
    if (mixed) {
      const inputs = list("calendarsWithCaseInvalidEras").map(value=>{
        fresh(value,ctx.Object.prototype);
        assert.deepEqual(Reflect.ownKeys(value),["calendar","era"],path);
        return {...value};
      });
      assert.deepEqual(errors,inputs,path);
      assert.deepEqual(passes,inputs.map(({calendar,era})=>({calendar,era:era.toLowerCase()})),path);
      assert.equal(lower.length,2*inputs.length,path);
    } else {
      assert.deepEqual(errors.map(x=>x.calendar),list("calendarsWithEras"),path);
      assert.deepEqual(passes.map(x=>x.calendar),year?list("calendarsWithoutEras"):[],path);
    }
    assert.ok(errors.length>0,path);
  } finally {
    for (const restore of undo.reverse()) restore();
  }
}

const emptySources = new Map([
  ["test/intl402/Temporal/PlainDate/from/calendar-invalid-era-empty-string.js","24b0b9333ec7f543cd013bc1faf52dea5851d0a4dd4491a9f8d5c790c57ca85b"],
  ["test/intl402/Temporal/PlainDateTime/from/calendar-invalid-era-empty-string.js","98397eac65d3540f9526686e8a96779e6aefd319504e4b6dca788fb0dca8647c"],
  ["test/intl402/Temporal/PlainMonthDay/from/calendar-invalid-era-empty-string.js","a9fec2c952208e6ded6cbc69992af4a66d8cc7682beaf0d249f365afecc1f74e"],
  ["test/intl402/Temporal/PlainYearMonth/from/calendar-invalid-era-empty-string.js","0d98d54e48894d98b86969e8e31980b8dfe7162724f18a68566d5190fb52f9ec"],
  ["test/intl402/Temporal/ZonedDateTime/from/calendar-invalid-era-empty-string.js","b7e669024d085d6f236f79254fa396a3944cbd3429c3223f3eb8bf98ea490f07"],
]);
export const emptyEraFiles = [...emptySources.keys()];
export const emptyEraConflict = path => emptySources.has(path);
export const emptyEraFailure = "missing eraYear with era present in calendar buddhist Expected a TypeError to be thrown but no exception was thrown at all";

export function validateEmptyEra(row,profile) {
  const site = eraValidationSite(row.path);
  assert.ok(site?.empty && emptyEraConflict(row.path),row.path);
  assert.equal(profile,site.profile,row.path);
  assert.equal(row.sha256,emptySources.get(row.path),row.path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],site.features,[],["assert.js","sta.js"]],row.path);
}

// The pinned runtime completes the first conversion normally. In a separate
// realm identify the call and result behind the failed harness assertion.
export function observeEmptyEraConflict(row,script,original,ctx) {
  const {path} = row, {family} = eraValidationSite(path);
  const type = new Script("Test262Error.prototype");
  const failure = realm => {
    const proto = type.runInContext(realm,{timeout:1000});
    assert.throws(()=>script.runInContext(realm,{timeout:1500}),error=>
      Object.getPrototypeOf(error)===proto && error.message===emptyEraFailure,path);
  };
  failure(original);
  const C = ctx.Temporal[family], calendar = "buddhist";
  let phase = "start";
  ctx.assert.throws = new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    assert.equal(phase,"start",path);
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(args[2],"missing eraYear with era present in calendar buddhist",path);
    phase = "expecting";
    return Reflect.apply(fn,self,args);
  }});
  C.from = new Proxy(C.from,{apply(fn,self,args) {
    assert.equal(phase,"expecting",path);
    assert.equal(self,C,path);
    assert.equal(args.length,1,path);
    const [bag] = args;
    const wanted = {year:2000,month:1,...(family==="PlainYearMonth"?{}:{day:1}),
      era:"",...(family==="ZonedDateTime"?{timeZone:"UTC"}:{}),calendar};
    assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(bag),Object.keys(wanted),path);
    assert.deepEqual({...bag},wanted,path);
    assert.ok(!("eraYear" in bag),path);
    const value = Reflect.apply(fn,self,args);
    assert.equal(Object.getPrototypeOf(value),C.prototype,path);
    assert.deepEqual([value.calendarId,value.monthCode],[calendar,"M01"],path);
    if (family!=="PlainYearMonth") assert.equal(value.day,1,path);
    if (family==="PlainMonthDay") {
      assert.equal(value.toString({calendarName:"always"}).slice(0,10),
        monthCatalogue(calendar).reference("M01",1),path);
    } else {
      assert.equal(value.year,2000,path);
      verifyDate(value,family,calendar,path,true);
    }
    phase = "returned";
    return value;
  }});
  failure(ctx);
  assert.equal(phase,"returned",path);
}
