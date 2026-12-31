import assert from "node:assert/strict";
import {speedPlan,traceSpeedPlan} from "./intl-speed.mjs";
import {checkSignPieces} from "./intl-sign.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/prototype/format/unit-ja-JP.js","00285ee0448a213844a2d5a4c1fddaf6b45a9842d322f6e34dcdf84bf162873e"],
  ["test/intl402/NumberFormat/prototype/format/unit-zh-TW.js","7b2c896b396aaded56095e444f872b8a69d6d630692bdfaffa7d1a832ca860ea"],
  ["test/intl402/NumberFormat/prototype/formatToParts/unit-ja-JP.js","7735c8b81855eb0e5a82d0cfceea4c38fd4e5e95c0d5939406d3ec351e9b6a56"],
  ["test/intl402/NumberFormat/prototype/formatToParts/unit-zh-TW.js","3e8ee57449ca7ae48c021333e8b937cf76d02357e029ec691eddd499e0ab34f8"]
]);
const parts=path=>path.includes("/formatToParts/");
export const intlSpeedSpacingSite=path=>paths.has(path);
export const intlSpeedSpacingProfile=path=>!paths.has(path)?undefined:
  parts(path)?"intlSpeedSpacingParts":"intlSpeedSpacing";

export function intlSpeedSpacingMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlSpeedSpacingProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-unified"],["testIntlNumberFormat.js"],
      ["assert.js","sta.js","testIntlNumberFormat.js"],["sloppy","strict"]],path);
}

// Independently identify an optional literal on either side of the
// number. The observed helper is invoked only by the actual Script.
function inspect(ctx,path) {
  assert.ok(paths.has(path),path);
  assert.equal(typeof ctx.getUnitSeparators,"function",path);
  const locale=path.slice(-8,-3),ja=locale==="ja-JP";
  assert.ok(ja||locale==="zh-TW",path);
  const gaps={},seen=new Set();
  let widthCount=0;
  for(const unitDisplay of ["short","narrow","long"]) {
    const nf=new ctx.Intl.NumberFormat(locale,{style:"unit",unit:"kilometer-per-hour",unitDisplay});
    const ps=nf.formatToParts(1);
    assert.ok(Array.isArray(ps),path);
    let i=0;
    const expected=[];
    function expect(k,v) {
      expected.push([k,v]);
      i++;
    }
    function gap() {
      if(ps[i]?.type!=="literal") return "";
      const v=ps[i].value;
      assert.equal(typeof v,"string",path);
      assert.ok(v.length>=1&&v.length<=64,path);
      expect("literal",v);
      widthCount++;
      return v;
    }
    const long=unitDisplay==="long";
    if(long) expect("unit",ja?"時速":"每小時");
    const prefix=long?gap():"";
    expect("integer","1");
    const suffix=gap();
    expect("unit",long?(ja?"キロメートル":"公里"):(ja?"km/h":"公里/小時"));
    checkSignPieces(ctx,ps,expected,path,seen);
    gaps[unitDisplay]={prefix,suffix};
  }
  const plan=speedPlan(ctx,path,gaps);
  assert.equal(plan.count,parts(path)?180+12*widthCount:18,path);
  return plan;
}

export const preflightIntlSpeedSpacing=(ctx,path)=>inspect(ctx,path).count;
export const traceIntlSpeedSpacing=(ctx,script,path)=>traceSpeedPlan(ctx,script,path,inspect(ctx,path));
