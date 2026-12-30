import assert from "node:assert/strict";
import {durationPatternPlan, checkDurationPattern, traceDurationPattern} from "./intl-duration-pattern.mjs";

const files=new Map([
  ["test/intl402/DurationFormat/prototype/formatToParts/formatToParts-style-default-en.js","1b8161a396d39f567f9892181561ae17dfd5e007ad0a080d1d131e812914956a"],
  ["test/intl402/DurationFormat/prototype/formatToParts/formatToParts-style-digital-en.js","889aca5049d1725233711e1131e066798589a4e3db911d11d37529a174a87123"],
  ["test/intl402/DurationFormat/prototype/formatToParts/formatToParts-style-long-en.js","369ddac1244d4904634f47b547a635e9b99f2df60362c3d765ebc0f82b880ace"],
  ["test/intl402/DurationFormat/prototype/formatToParts/formatToParts-style-narrow-en.js","b15cf000fdaa9ed6bbaf508cd5da03de866eb38b3e6c9644e1b9b35afb83bc7d"],
  ["test/intl402/DurationFormat/prototype/formatToParts/formatToParts-style-short-en.js","c36bd795b9340846b4ff18653ec25deb0549d5bacd0f0a9d5f5132eb0a310938"],
  ["test/intl402/DurationFormat/prototype/formatToParts/negative-duration-formatToParts-style-default-en.js","9ad8dcfe6843274d76d7ff1a806276af4e95a8cb4708c83707106e284c0c335b"],
  ["test/intl402/DurationFormat/prototype/formatToParts/negative-duration-formatToParts-style-digital-en.js","05a9ab6776c962a86e94641ce283f25e0fc1a48055b2500ce4dc4a1fbcaae29c"],
  ["test/intl402/DurationFormat/prototype/formatToParts/negative-duration-formatToParts-style-long-en.js","889c6f65691d817c42baae7a69a1198cdd21be3a0d91ec3389a3c3a2825d0b1e"],
  ["test/intl402/DurationFormat/prototype/formatToParts/negative-duration-formatToParts-style-narrow-en.js","6dfdea49239934d5dba4899b7352451a169e206fde1db510edf621a0da67fc44"],
  ["test/intl402/DurationFormat/prototype/formatToParts/negative-duration-formatToParts-style-short-en.js","7640d4619ddddc6248980323eaa4e593aacb4f1125ec1321a919f506e44d7476"],
  ["test/intl402/DurationFormat/prototype/formatToParts/negative-duration-with-leading-zero-style-default-en.js","24bdcb76b950aa6854a0207ded5bd9cfb92b936cad32e1405a66f39c37088578"],
  ["test/intl402/DurationFormat/prototype/formatToParts/negative-duration-with-leading-zero-style-digital-en.js","b785a43ebaf25267bd6212fe7da3524c60a3b050833283d52c6758ee5ccee6e9"],
  ["test/intl402/DurationFormat/prototype/formatToParts/negative-duration-with-leading-zero-style-long-en.js","d8f4206734f737c59de6dbbfb777bbcb9a453b2f2ee1eb9e4b5d4990358adfb7"],
  ["test/intl402/DurationFormat/prototype/formatToParts/negative-duration-with-leading-zero-style-narrow-en.js","4a74b1bcd8628bf3384e485d35ba8c64c18953b547b189345a100a34e9c4c7ff"],
  ["test/intl402/DurationFormat/prototype/formatToParts/negative-duration-with-leading-zero-style-short-en.js","e884f393fd80a03f03bb4a60dbb3522d401dc45d9bdeec1e3a1d1975036da0bb"]
]);
export const intlDurationPatternPartsSite=path=>files.has(path);
export function intlDurationPatternPartsMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDurationPatternParts",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DurationFormat"],["testIntl.js"],
      ["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

export function preflightIntlDurationPatternParts(ctx,path) {
  assert.ok(files.has(path),path);
  const {options,duration}=durationPatternPlan(path,true);
  checkDurationPattern(ctx,path,options,duration);
  assert.equal("unit" in ctx.Object.prototype,false,path);
  return true;
}

function examine(ctx,parts,layout,seen,path) {
  const claim=(x,proto)=>{
    assert.equal(Object.getPrototypeOf(x),proto,path);
    assert.equal(seen.has(x),false,path);
    seen.add(x);
  };
  assert.equal(Array.isArray(parts),true,path);
  assert.ok(parts.length>0 && parts.length<=13107200,path);
  assert.equal(parts.length,layout.length,path);
  claim(parts,ctx.Array.prototype);
  assert.deepEqual(Reflect.ownKeys(parts),[...layout.keys()].map(String).concat("length"),path);
  assert.deepEqual(Object.getOwnPropertyDescriptor(parts,"length"),
    {value:layout.length,writable:true,configurable:false,enumerable:false},path);
  for(const [i,ref] of layout.entries()) {
    const slot=Object.getOwnPropertyDescriptor(parts,String(i));
    assert.ok(slot?.enumerable && slot.configurable && slot.writable,path);
    const obj=slot.value;
    claim(obj,ctx.Object.prototype);
    assert.deepEqual(Reflect.ownKeys(obj),Reflect.ownKeys(ref),path);
    assert.equal("unit" in obj,"unit" in ref,path);
    for(const [k,v] of Object.entries(ref)) {
      assert.equal(typeof v,"string",path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(obj,k),
        {value:v,writable:true,enumerable:true,configurable:true},path);
    }
    if(!("unit" in ref)) assert.equal(obj.unit,undefined,path);
  }
}

export function traceIntlDurationPatternParts(ctx,script,path) {
  assert.ok(files.has(path),path);
  assert.equal("unit" in ctx.Object.prototype,false,path);
  const seen=new Set();
  return traceDurationPattern(ctx,script,path,true,{
    expected(ctx,expected,layout,path) {
      examine(ctx,expected,layout,seen,path);
    },
    actual(ctx,actual,expected,layout,p,path) {
      examine(ctx,actual,layout,seen,path);
      const msg="Using style : "+p.label;
      const checks=[
        [true,true,msg+": expected is Array"],
        [true,true,msg+": actual is Array"],
        [actual.length,expected.length,msg+": length"]
      ];
      for(let i=0;i<layout.length;i++) {
        const x=actual[i], y=expected[i], unit="unit for entry "+i;
        checks.push([x.type,y.type,"type for entry "+i],[x.value,y.value,"value for entry "+i]);
        if(p.negative) checks.push(["unit" in x,"unit" in y,unit]);
        if(p.negative?("unit" in y):y.unit) checks.push([x.unit,y.unit,unit]);
      }
      return checks;
    }
  });
}
