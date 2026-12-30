import assert from "node:assert/strict";
import {calibrate,traceNumberRows} from "./intl-number-rows.mjs";

const files=new Map([
  ["test/intl402/NumberFormat/prototype/format/useGrouping-de-DE.js","aaff2cddf2d705e22b1a4e1b6bd2df6e705a51bd12cf96648e0499aa5733117a"],
  ["test/intl402/NumberFormat/prototype/format/useGrouping-en-IN.js","de49eab6f8ec8a95a75eecdd7f5a0dd425eccc6f8c4620b411760b133b0d155d"],
  ["test/intl402/NumberFormat/prototype/format/useGrouping-en-US.js","268e58a07e74bf28cfd19af5638054a7b599d23949fdd83db0f5a12bce9887ca"],
  ["test/intl402/NumberFormat/prototype/format/useGrouping-extended-de-DE.js","8788f9195927a814112f17a4ca503f7610c807b4ba1702ea543c5774495c03fd"],
  ["test/intl402/NumberFormat/prototype/format/useGrouping-extended-en-IN.js","f89dfca33798083219316744ef4c47114813d3a685612e41926fc8cbcff5c372"],
  ["test/intl402/NumberFormat/prototype/format/useGrouping-extended-en-US.js","a0989996a5eebb7af8689d9dfd5645f3eba8a8a30be9834f4cbb0d2898c79f93"]
]);
export const intlGroupingSite=path=>files.has(path);
export function intlGroupingMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlGrouping",path);
  assert.equal(row.sha256,files.get(path),path);
  const features=path.includes("Grouping-extended-")?["Intl.NumberFormat-v3"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function expected(locale,mode,compact,n) {
  if (compact && locale!=="de-DE" && n>=1000) {
    const lakh=locale==="en-IN" && n>=100000;
    return [["integer",String(n/(lakh ? 100000 : 1000))],["compact",lakh?"L":"K"]];
  }
  let prefix=String(n);
  if (mode===false || prefix.length<(mode==="min2" ? 5 : 4))
    return [["integer",prefix]];
  const groups=[],secondary=locale==="en-IN"?2:3;
  for(let width=3;prefix.length>width;width=secondary) {
    groups.unshift(["group",locale==="de-DE"?".":","],["integer",prefix.slice(-width)]);
    prefix=prefix.slice(0,-width);
  }
  return [["integer",prefix],...groups];
}

function plan(path,control) {
  const locale=path.slice(-8,-3);
  const choices=path.includes("Grouping-extended-") ?
    [[{useGrouping:"always"},"always",'"always"'],[{useGrouping:"min2"},"min2",'"min2"'],
      [{notation:"compact"},"min2",'notation: "compact"']] :
    [[{},"auto","(omitted)"],[{useGrouping:true},"always","true"],[{useGrouping:false},false,"false"]];
  return choices.map(([options,mode,message])=>{
    const compact=options.notation==="compact";
    const inputs=control ? [234,2000,23000,300000] :
      locale==="de-DE" && options.useGrouping===true ? [100,1000,100000] : [100,1000,10000,100000];
    return {locale,options,info:{notation:compact?"compact":"standard",useGrouping:mode,
      style:"decimal",signDisplay:"auto",minimumFractionDigits:0,
      maximumFractionDigits:compact?0:3,roundingPriority:compact?"morePrecision":"auto"},
      calls:inputs.map(x=>({x,expect:expected(locale,mode,compact,x),message}))};
  });
}
export function preflightIntlGrouping(ctx,path) {
  calibrate(ctx,path,plan(path,true));
}
export function traceIntlGrouping(ctx,script,path) {
  return traceNumberRows(ctx,script,path,plan(path,false),false);
}
