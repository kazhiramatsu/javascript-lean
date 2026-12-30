import {signMetadata} from "./intl-sign.mjs";
import {calibrate,traceNumberRows} from "./intl-number-rows.mjs";

const files=new Map([
  ["test/intl402/NumberFormat/prototype/format/notation-compact-de-DE.js","f632823d6fa3c67a88c7a4f47d7ff9f159c0abd03ec810976ae90bb9d7abd90d"],
  ["test/intl402/NumberFormat/prototype/format/notation-compact-en-US.js","081bf1c186ce8f641e3a537675ef2aab71586cf5bfdf6660ed63ec43e3d59469"],
  ["test/intl402/NumberFormat/prototype/format/notation-compact-ja-JP.js","48b0a706d74269ef2f16787f1a42bed41780e7db0c93e7d045d955da99a24c0f"],
  ["test/intl402/NumberFormat/prototype/format/notation-compact-ko-KR.js","0b6f0075a5818da76675c22121ffb221719acd63048aeaa90523b46a79baeaca"],
  ["test/intl402/NumberFormat/prototype/format/notation-compact-zh-TW.js","269eabebf6202042b26607e36eca92613389311089ed0f052c69e9aa3c435a12"],
  ["test/intl402/NumberFormat/prototype/formatToParts/notation-compact-de-DE.js","0e107bd76dddf65120485aac127a991bbf7f6e461b5aa481c22eb6079d4bbe15"],
  ["test/intl402/NumberFormat/prototype/formatToParts/notation-compact-en-US.js","ddae71e546f99066e867478ff2c7d3686bf457e644ef2d34089bdf7eb73b50bd"],
  ["test/intl402/NumberFormat/prototype/formatToParts/notation-compact-ja-JP.js","b43ec792fdfb7dc57ba4f241c726f75a935226182ea3ffd8bf7ed6a17fb03e96"],
  ["test/intl402/NumberFormat/prototype/formatToParts/notation-compact-ko-KR.js","041d19f6c94d47194cff314bf91dc460c9b63658858157a1c29700826b3d95ce"],
  ["test/intl402/NumberFormat/prototype/formatToParts/notation-compact-zh-TW.js","0947f94100319cb2d30b8459f37f0e7393295b50b771f05521f88820e969f5ca"]
]);
export const intlCompactSite=path=>files.has(path);
export const intlCompactMetadata=(row,profile)=>signMetadata(row,profile,files,"intlCompact");

const values=[987654321,98765432,98765,9876,159,15.9,1.59,0.159,0.0159,0.00159,-Infinity,Infinity,NaN];
const widths=["short","long"];

function localePower(locale,width,m) {
  if (locale==="de-DE" || locale==="en-US") {
    if (m>=6) return 6;
    if (m>=3 && (locale==="en-US" || width==="long")) return 3;
    return 0;
  }
  return m>=8 ? 8 : m>=4 ? 4 : m>=3 && locale==="ko-KR" ? 3 : 0;
}

function labels(locale,width,e) {
  if (!e) return [];
  const short=width==="short";
  switch(locale) {
    case "en-US":
      return short ? [["compact",e===6?"M":"K"]] :
        [["literal"," "],["compact",e===6?"million":"thousand"]];
    case "de-DE":
      return short ? [["literal","\u00a0"],["compact","Mio."]] :
        [["literal"," "],["compact",e===6?"Millionen":"Tausend"]];
    case "zh-TW": return [["compact",e===8?"億":"萬"]];
    case "ja-JP": return [["compact",e===8?"億":"万"]];
    case "ko-KR": return [["compact",e===8?"억":e===4?"만":"천"]];
    default:throw new Error(locale);
  }
}

function expected(locale,width,x) {
  if (Number.isNaN(x)) return [["nan",locale==="zh-TW"?"非數值":"NaN"]];
  if (x===Infinity) return [["infinity","∞"]];
  if (x===-Infinity) return [["minusSign","-"],["infinity","∞"]];
  const [whole,fraction=""]=String(x).split(".");
  const digits=(whole+fraction).replace(/^0+/,"");
  const magnitude=digits.length-fraction.length-1;
  const e=localePower(locale,width,magnitude);
  const places=Math.max(0,1-magnitude+e),shift=places-e-fraction.length;
  const n=BigInt(digits)*10n**BigInt(Math.max(0,shift));
  const d=10n**BigInt(Math.max(0,-shift));
  const r=(2n*n+d)/(2n*d);
  if (String(r).length-1-places!==magnitude-e)
    throw new Error("Outside calibrated magnitude window");
  const den=10n**BigInt(places);
  const prefix=String(r/den),suffix=String(r%den).padStart(places,"0").replace(/0+$/,"");
  const ps=[],de=locale==="de-DE";
  if (prefix.length>=5)
    ps.push(["integer",prefix.slice(0,-3)],["group",de?".":","],["integer",prefix.slice(-3)]);
  else ps.push(["integer",prefix]);
  if(suffix) ps.push(["decimal",de?",":"."],["fraction",suffix]);
  return ps.concat(labels(locale,width,e));
}

function records(path,xs,parts) {
  const locale=path.slice(-8,-3);
  const run=(width,inputs)=>({
    locale, options:{notation:"compact",compactDisplay:width},
    info:{notation:"compact",compactDisplay:width,style:"decimal",signDisplay:"auto",
      minimumFractionDigits:0,maximumFractionDigits:0,minimumSignificantDigits:1,
      maximumSignificantDigits:2,roundingPriority:"morePrecision",useGrouping:"min2"},
    calls:inputs.map(x=>({x,expect:expected(locale,width,x),
      message:parts ? "Compact "+width+": "+x : undefined}))
  });
  return parts ? xs.flatMap(x=>widths.map(width=>run(width,[x]))) :
    widths.map(width=>run(width,xs));
}

export function preflightIntlCompact(ctx,path) {
  calibrate(ctx,path,records(path,[747000000,65400000,77000,7780,0.01343,-Infinity,NaN],false));
}
export function traceIntlCompact(ctx,script,path) {
  const parts=path.includes("/formatToParts/");
  return traceNumberRows(ctx,script,path,records(path,values,parts),parts);
}
