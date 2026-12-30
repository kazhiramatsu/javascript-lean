import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/BigInt/prototype/toLocaleString/de-DE.js","dd46e73e0473f74506641bdaccf9139afb8a1ffa09c28fa2487ec2b34d9cfbdc"],
  ["test/intl402/BigInt/prototype/toLocaleString/en-US.js","62ce0aced64c1043c3242bc95f62ee7608c70d704944358dd413cfc8a3cf99da"]
]);
export const intlBigDecimalSite=path=>paths.has(path);
export const intlBigDecimalProfile=path=>paths.has(path)?"intlBigDecimal":undefined;
export function intlBigDecimalMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,"intlBigDecimal",path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["BigInt"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// CLDR 49, latn decimal and percent patterns for the two selected regions.
// Use exact integer arithmetic, never the host Number formatter as oracle.
function pieces(locale,value,option) {
  const de=locale==="de-DE", pct=option?.style==="percent";
  const places=option?.minimumFractionDigits??0;
  let n=value*(pct?100n:1n);
  const precision=option?.maximumSignificantDigits;
  if(precision) {
    const unit=10n**BigInt(Math.max(0,n.toString().length-precision));
    n=(n+unit/2n)/unit*unit;
  }
  const groups=[];
  let remaining=n.toString();
  while(remaining.length>3) {
    groups.unshift(remaining.slice(-3));
    remaining=remaining.slice(0,-3);
  }
  const parts=[["integer",remaining]];
  for(const group of groups) parts.push(["group",de?".":","],["integer",group]);
  if(places) parts.push(["decimal",de?",":"."],["fraction","0".repeat(places)]);
  if(pct) {
    if(de) parts.push(["literal","\u00a0"]);
    parts.push(["percentSign","%"]);
  }
  return parts;
}
function schedule(path) {
  assert.ok(paths.has(path),path);
  const locale=path.endsWith("de-DE.js")?"de-DE":"en-US";
  const sample=88776655n, sig={maximumSignificantDigits:4};
  const rows=[[0n],[0n],[sample,sig],[sample,{...sig,style:"percent"}],
    [sample,{minimumFractionDigits:3}],[9007199254740991n*10n]];
  return rows.map(([value,option])=>{
    const parts=pieces(locale,value,option);
    return {locale,value,option,parts,text:parts.map(p=>p[1]).join("")};
  });
}
export function preflightIntlBigDecimal(ctx,path) {
  const rows=schedule(path);
  for(const {locale,value,option,parts,text} of rows) {
    const f=new ctx.Intl.NumberFormat(locale,option),ro=f.resolvedOptions();
    assert.equal(ro.locale,locale,path);
    assert.equal(ro.numberingSystem,"latn",path);
    assert.equal(ro.style,option?.style??"decimal",path);
    assert.equal(ro.roundingMode,"halfExpand",path);
    assert.equal(ro.notation,"standard",path);
    assert.equal(ro.useGrouping,"auto",path);
    if(option?.maximumSignificantDigits) {
      assert.equal(ro.minimumSignificantDigits,1,path);
      assert.equal(ro.maximumSignificantDigits,4,path);
    } else {
      assert.equal(ro.minimumFractionDigits,option?.minimumFractionDigits??0,path);
      assert.equal(ro.maximumFractionDigits,3,path);
    }
    assert.deepEqual(Array.from(f.formatToParts(value),p=>[p.type,p.value]),parts,path);
    assert.equal(f.format(value),text,path);
  }
  return rows.length;
}

export function traceIntlBigDecimal(ctx,script,path) {
  const rows=schedule(path),undo=[];
  let reported=0,waiting=false;
  try {
    hookNumberUnit(undo,ctx.BigInt.prototype,"toLocaleString",{apply(fn,self,args) {
      assert.equal(waiting,false,path);
      const {value,locale,option,text}=rows[reported];
      assert.equal(self,value,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],locale,path);
      if(option) {
        assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(args[1]),Object.keys(option),path);
        for(const [key,val] of Object.entries(option)) assert.equal(args[1][key],val,path);
      } else assert.equal(args[1],undefined,path);
      const actual=Reflect.apply(fn,self,args);
      assert.equal(actual,text,path);
      waiting=true;
      return actual;
    }},path);
    hookNumberUnit(undo,ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(waiting,true,path);
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[rows[reported].text,rows[reported].text],path);
      const result=Reflect.apply(fn,self,args);
      waiting=false;
      reported++;
      return result;
    }},path);
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(waiting,false,path);
    assert.equal(reported,rows.length,path);
    return reported;
  } finally {
    for(const restore of undo) restore();
  }
}
