import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {dateMethods,observeDateTable} from "./intl-date-receiver.mjs";
import {abruptRows,observeAbrupt} from "./intl-numeric-abrupt.mjs";

const files=new Map([
  ["test/intl402/Date/prototype/throws-same-exceptions-as-DateTimeFormat.js","4d81023904189286dbd4e6db1bc9df11912d87dc963783e38ca9861e74e04371"]
]);
export const intlDateMirrorSite=path=>files.has(path);
export function intlDateMirrorMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDateMirror",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// A valid time is required by Date.prototype.toLocale* before the locale or
// options can be inspected. UTCOffset does not match "invalid". Its absence
// from the named-zone registry is an explicit condition, including aliases.
export function preflightIntlDateMirror(ctx,path) {
  assert.ok(files.has(path),path);
  assert.ok(Number.isFinite(new ctx.Date().getTime()),path);
  const names=Array.from(ctx.Intl.supportedValuesOf("timeZone"));
  assert.ok(names.length>0&&!names.some(n=>n.toLowerCase()==="invalid"),path);
  assert.throws(()=>new ctx.Intl.DateTimeFormat("en",{timeZone:"InVaLiD",hour12:false}),
    e=>Object.getPrototypeOf(e)===ctx.RangeError.prototype,path);
}

const keys=["localeMatcher","calendar","numberingSystem","hour12","hourCycle","timeZone",
  "weekday","era","year","month","day","dayPeriod","hour","minute","second",
  "fractionalSecondDigits","timeZoneName","formatMatcher","dateStyle","timeStyle"];

export function traceIntlDateMirror(ctx,script,path) {
  preflightIntlDateMirror(ctx,path);
  const undo=[],D=ctx.Date, seen=new Set();
  const options=[[{localeMatcher:null},1],[{timeZone:"invalid"},6],
    [{hour:"long"},13],[{formatMatcher:"invalid"},18]];
  let active=false, pending;
  try {
    const complete=observeDateTable(undo,ctx,path,()=>{ active=true; });
    hookNumberUnit(undo,ctx,"Date",{
      construct(fn,args,target) {
        assert.ok(active,path);
        assert.equal(pending,undefined,path);
        assert.equal(target,ctx.Date,path);
        assert.equal(args.length,0,path);
        pending=Reflect.construct(fn,args,target);
        assert.equal(Object.getPrototypeOf(pending),D.prototype,path);
        assert.ok(Number.isFinite(Reflect.apply(D.prototype.getTime,pending,[])),path);
        assert.ok(!seen.has(pending),path);
        seen.add(pending);
        return pending;
      }
    },path);
    const methods=dateMethods.map(name=>({
      proto:D.prototype,name,label:"Date.prototype."+name,skip:0,
      validate(self) {
        assert.ok(pending,path);
        assert.equal(self,pending,path);
        pending=undefined;
      }
    }));
    const rows=methods.flatMap(({label:methodLabel})=>
      abruptRows(ctx,options,keys).map(row=>({...row,methodLabel})));
    const n=observeAbrupt(ctx,script,path,{methods,rows,owner:"DateTimeFormat",suffix:""});
    complete();
    assert.equal(pending,undefined,path);
    assert.equal(seen.size,24,path);
    assert.equal(n,24,path);
    return n;
  } finally {
    for(const restore of undo) restore();
  }
}
