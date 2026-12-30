import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/temporal-zoneddatetime-not-supported.js","0acd89d3d948f89ad3ecd4c17805b63363e7a47345c5e3ccc6114a91ea312394"],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-zoneddatetime-not-supported.js","374c12848fe7ec0641eb1029b42ac9c951b235e7713db60986f772186518a1dd"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-zoneddatetime-not-supported.js","e017ee879f39e1f0fd5b74689a121e5f70e6d9d454eda83c166b70394fa92d44"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-zoneddatetime-not-supported.js","bcd59ef82175ec4c0eb1642d1712fb74194551cdb8df02d4d9675c35053aba4b"]
]);
// These are the calls in the pinned scripts. Both range filenames name
// the opposite method. Keep this table indexed by the pinned source.
const calls=new Map([
  ["0acd89d3d948f89ad3ecd4c17805b63363e7a47345c5e3ccc6114a91ea312394","format"],
  ["374c12848fe7ec0641eb1029b42ac9c951b235e7713db60986f772186518a1dd","formatRangeToParts"],
  ["e017ee879f39e1f0fd5b74689a121e5f70e6d9d454eda83c166b70394fa92d44","formatRange"],
  ["bcd59ef82175ec4c0eb1642d1712fb74194551cdb8df02d4d9675c35053aba4b","formatToParts"]
]);
export const intlDateZonedSite=path=>files.has(path);
export function intlDateZonedMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlDateZoned",path);
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const field=value=>({value,enumerable:true,writable:true,configurable:true});
const keys=["locale","calendar","numberingSystem","timeZone","year","month","day"];
function options(ctx,record,path) {
  assert.equal(Object.getPrototypeOf(record),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(record),keys,path);
  for(const k of keys)
    assert.deepEqual(Object.getOwnPropertyDescriptor(record,k),field(record[k]),path);
  assert.match(record.locale,/^[a-z]{2,3}(?:-[A-Z][a-z]{3})?(?:-(?:[A-Z]{2}|[0-9]{3}))?$/,path);
  assert.deepEqual([record.calendar,record.numberingSystem,record.timeZone],["gregory","latn","UTC"],path);
  for(const key of ["year","month","day"]) assert.ok(["numeric","2-digit"].includes(record[key]),path);
}
export function preflightIntlDateZoned(ctx,path) {
  assert.ok(files.has(path),path);
  const dtf=new ctx.Intl.DateTimeFormat();
  options(ctx,dtf.resolvedOptions(),path);
  const sample=new ctx.Temporal.ZonedDateTime(0n,"UTC");
  assert.deepEqual([sample.calendarId,sample.timeZoneId],["iso8601","UTC"],path);
  assert.equal(typeof dtf[calls.get(files.get(path))],"function",path);
  return true;
}

export function traceIntlDateZoned(ctx,script,path) {
  assert.ok(files.has(path),path);
  const method=calls.get(files.get(path)),pair=method.startsWith("formatRange");
  const DF=ctx.Intl.DateTimeFormat,Z=ctx.Temporal.ZonedDateTime;
  const undo=[],seen=[],objects=[];
  let dtf,resolved,thrown;
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  function invoke(fn,self,args) {
    seen.push(method);
    assert.equal(self,dtf,path);
    assert.equal(args.length,pair?2:1,path);
    for(let i=0;i<args.length;++i) assert.equal(args[i],objects[i],path);
    try {
      Reflect.apply(fn,self,args);
    } catch(error) {
      assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
      assert.equal(thrown,undefined,path);
      thrown=error;
      seen.push("TypeError");
      throw error;
    }
    assert.fail(path+" unexpectedly returned");
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,0,path);
      seen.push("formatter");
      dtf=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(dtf),DF.prototype,path);
      return dtf;
    }});
    hook(DF.prototype,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(self,dtf,path);
      assert.equal(args.length,0,path);
      seen.push("resolved");
      resolved=Reflect.apply(fn,self,args);
      options(ctx,resolved,path);
      return resolved;
    }});
    hook(ctx.Temporal,"ZonedDateTime",{construct(fn,args,target) {
      assert.equal(target,ctx.Temporal.ZonedDateTime,path);
      assert.deepEqual(Array.from(args),[objects.length?1_000_000_000n:0n,resolved.timeZone],path);
      const z=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(z),Z.prototype,path);
      assert.deepEqual([z.epochNanoseconds,z.calendarId,z.timeZoneId],[args[0],"iso8601","UTC"],path);
      assert.ok(!objects.includes(z),path);
      seen.push("zoned");
      objects.push(z);
      return z;
    }});
    hook(Z.prototype,"valueOf",{apply(){assert.fail(path+" attempted ZonedDateTime coercion");}});
    hook(Z.prototype,"toLocaleString",{apply(fn,self,args) {
      assert.equal(self,objects[0],path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],undefined,path);
      const rest=args[1];
      assert.notEqual(rest,resolved,path);
      assert.equal(Object.getPrototypeOf(rest),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(rest),keys.filter(k=>k!=="timeZone"),path);
      assert.equal("timeZone" in rest,false,path);
      for(const k of Reflect.ownKeys(rest))
        assert.deepEqual(Object.getOwnPropertyDescriptor(rest,k),field(resolved[k]),path);
      seen.push("locale");
      const result=Reflect.apply(fn,self,args);
      assert.equal(typeof result,"string",path);
      return result;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      seen.push("checked");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),["string","string","toLocaleString() with same options succeeds"],path);
      return Reflect.apply(fn,self,args);
    }});
    hook(ctx.assert,"throws",{apply(fn,self,args) {
      seen.push("begin");
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.TypeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(args[2],method+"() does not support Temporal.ZonedDateTime",path);
      const result=Reflect.apply(fn,self,args);
      assert.ok(thrown,path);
      seen.push("end");
      return result;
    }});
    if(method==="format") {
      const d=Object.getOwnPropertyDescriptor(DF.prototype,method);
      Object.defineProperty(DF.prototype,method,{...d,get:new Proxy(d.get,{apply(fn,self,args) {
        assert.equal(self,dtf,path);
        assert.equal(args.length,0,path);
        seen.push("getter");
        return new Proxy(Reflect.apply(fn,self,args),{apply:invoke});
      }})});
      undo.unshift(()=>Object.defineProperty(DF.prototype,method,d));
    } else hook(DF.prototype,method,{apply:invoke});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.deepEqual(seen,["formatter","resolved","zoned","locale","checked",
      ...(pair?["zoned"]:[]),"begin",...(method==="format"?["getter"]:[]),method,"TypeError","end"],path);
    options(ctx,resolved,path);
    return 2;
  } finally {
    for(const restore of undo) restore();
  }
}
