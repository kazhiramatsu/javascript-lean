import assert from "node:assert/strict";
import {helperTrace,sanctionedVisits} from "./intl-sanctioned.mjs";
import {hookNumberUnit,unitOptions} from "./intl-number-unit.mjs";

const paths=new Map([
    ["test/intl402/NumberFormat/prototype/format/units.js","66bea2fba5a92cf1ed35e1275f52aa51258553274af7d3e3fd6042fedefa3347"]
]);
export const intlSanctionedFormatSite=path=>paths.has(path);
export function intlSanctionedFormatMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.equal(profile,"intlSanctionedFormat",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-unified"],["testIntl.js"],
      ["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

function defaults(options,path) {
  assert.equal(options.numberingSystem,"latn",path);
  assert.equal(options.notation,"standard",path);
  assert.equal(options.minimumIntegerDigits,1,path);
  assert.equal(options.minimumFractionDigits,0,path);
  assert.equal(options.maximumFractionDigits,3,path);
  assert.equal(options.roundingMode,"halfExpand",path);
  assert.equal(options.roundingIncrement,1,path);
  assert.equal(options.signDisplay,"auto",path);
}

// Build independent data witnesses with formatToParts before touching
// the script or Number.prototype.toLocaleString. Never use the result of
// format or toLocaleString to infer which comparisons should succeed.
export function preflightIntlSanctionedFormat(ctx,path) {
  assert.ok(paths.has(path),path);
  const C=ctx.Intl.NumberFormat;
  const baseline=new C();
  const plain=baseline.resolvedOptions();
  defaults(plain,path);
  assert.equal(plain.style,"decimal",path);
  const tag=plain.locale;
  assert.match(tag,/^(?:ab|af|de|en|ff|fr|pt|th|zu)(?:-(?:BR|CA|CD|RT|TH|US))?$/,path);
  assert.equal(ctx.isCanonicalizedStructurallyValidLanguageTag(tag),true,path);
  assert.deepEqual(Array.from(baseline.formatToParts(123),p=>[p.type,p.value]),
    [["integer","123"]],path);
  const units=new Map();
  for(const unit of new Set(sanctionedVisits)) {
    const service=new C(undefined,{style:"unit",unit});
    const resolved=service.resolvedOptions();
    defaults(resolved,path);
    assert.equal(resolved.locale,tag,path);
    assert.equal(resolved.style,"unit",path);
    assert.equal(resolved.unit,unit,path);
    assert.equal(resolved.unitDisplay,"short",path);
    const parts=Array.from(service.formatToParts(123));
    let numeral=0, visible=false;
    for(const {type,value} of parts) {
      assert.equal(typeof value,"string",unit);
      if(type==="integer") {
        assert.equal(value,"123",unit);
        numeral++;
      } else if(type==="unit") {
        if(value.length) visible=true;
      } else assert.equal(type,"literal",unit);
    }
    assert.equal(numeral,1,unit);
    assert.ok(visible,unit);
    units.set(unit,parts.map(p=>p.value).join(""));
  }
  assert.equal(units.size,2070,path);
  return {tag,units};
}

export function traceIntlSanctionedFormat(ctx,script,path) {
  const {units}=preflightIntlSanctionedFormat(ctx,path);
  const undo=[];
  let phase="helper", visited=0, first, second;
  try {
    const finish=helperTrace(undo,ctx,path,()=>{
      assert.equal(phase,"helper",path);
      phase="supplied";
    });
    hookNumberUnit(undo,ctx.Number.prototype,"toLocaleString",{
      apply(fn,self,args) {
        assert.equal(self,123,path);
        if(phase==="supplied") {
          assert.equal(args.length,2,path);
          assert.equal(args[0],undefined,path);
          const unit=sanctionedVisits[visited];
          assert.ok(units.has(unit),path);
          const {options,check}=unitOptions(ctx,path,args[1],{style:"unit",unit});
          first=Reflect.apply(fn,self,[undefined,options]);
          check();
          assert.equal(first,units.get(unit),unit);
          phase="omitted";
          return first;
        }
        assert.equal(phase,"omitted",path);
        assert.equal(args.length,0,path);
        second=Reflect.apply(fn,self,args);
        assert.equal(second,"123",path);
        phase="compare";
        return second;
      }
    },path);
    hookNumberUnit(undo,ctx.assert,"notSameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"compare",path);
        assert.deepEqual(Array.from(args),[first,second],path);
        const result=Reflect.apply(fn,self,args);
        visited++;
        phase="supplied";
        return result;
      }
    },path);
    assert.equal(script.runInContext(ctx,{timeout:8500}),undefined,path);
    finish();
    assert.equal(phase,"supplied",path);
    assert.equal(visited,4095,path);
    return visited;
  } finally {
    for(const restore of undo) restore();
  }
}
