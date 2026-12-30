import {signMetadata} from "./intl-sign.mjs";
import {calibrate,traceNumberRows} from "./intl-number-rows.mjs";

const files=new Map([
  ["test/intl402/NumberFormat/prototype/format/engineering-scientific-de-DE.js","9d218bfa54f85a47925e55e84a49442bc9e85f04c611ba5ac2461786b6eed48b"],
  ["test/intl402/NumberFormat/prototype/format/engineering-scientific-en-US.js","7e0a8396cfe4e812af51a76e04af1c3a34838b391b91747d5c7713d6ae9cfd8c"],
  ["test/intl402/NumberFormat/prototype/format/engineering-scientific-ja-JP.js","e1f675cde618984711ed63d86b13730ab2dbefb793fcf7390eeb90fdd9f664a5"],
  ["test/intl402/NumberFormat/prototype/format/engineering-scientific-ko-KR.js","bd52a40fcdd05c0254cbe5342f5689f682341ce0aa5ae1ef8eaef4ec8f9d90f6"],
  ["test/intl402/NumberFormat/prototype/format/engineering-scientific-zh-TW.js","71d21a1d44d0bb924fee984a25b92a334931f113408059cc4683135fd04e6a86"],
  ["test/intl402/NumberFormat/prototype/formatToParts/engineering-scientific-de-DE.js","1da8cefa5b0796df4a3fa8c8ffed7942e9885e919424147574037fcbb628ab81"],
  ["test/intl402/NumberFormat/prototype/formatToParts/engineering-scientific-en-US.js","4b32bbf59d20f5437b1f91d510075d195a4f11d027baa114d68c5e612a9db0e4"],
  ["test/intl402/NumberFormat/prototype/formatToParts/engineering-scientific-ja-JP.js","fbe5279a1bbfc52c4a768935e13258a1782fde954acef312f2a120d9a1cc2d2b"],
  ["test/intl402/NumberFormat/prototype/formatToParts/engineering-scientific-ko-KR.js","a7c05a8dcdc2de5f43007e9fbf51cff8db40d133de5ec0286a7346979ab8032d"],
  ["test/intl402/NumberFormat/prototype/formatToParts/engineering-scientific-zh-TW.js","6094663bece9c805eedc11691a9d24973108760c5a8e3763291daccdc7ed3a06"]
]);
export const intlExponentSite=path=>files.has(path);
export const intlExponentMetadata=(row,profile)=>signMetadata(row,profile,files,"intlExponent");

const argumentsList=[0.000345,0.345,3.45,34.5,543,5430,543000,543211.1,-Infinity,Infinity,NaN];

function expected(locale,notation,x) {
  if (Number.isNaN(x)) return [["nan",locale==="zh-TW"?"非數值":"NaN"]];
  if (x===Infinity) return [["infinity","∞"]];
  if (x===-Infinity) return [["minusSign","-"],["infinity","∞"]];
  const [whole,fraction=""]=String(x).split(".");
  const digits=(whole+fraction).replace(/^0+/,"");
  const magnitude=digits.length-fraction.length-1;
  const power=m=>notation==="engineering" ? 3*Math.floor(m/3) : m;
  const rounded=e=>{
    const shift=3-fraction.length-e;
    const n=BigInt(digits)*10n**BigInt(Math.max(0,shift));
    const denominator=10n**BigInt(Math.max(0,-shift));
    return (2n*n+denominator)/(2n*denominator);
  };
  let e=power(magnitude),value=rounded(e);
  if (value!==0n && String(value).length-4!==magnitude-e) {
    e=power(magnitude+1);
    value=rounded(e);
  }
  const ps=[["integer",String(value/1000n)]];
  const tail=String(value%1000n).padStart(3,"0").replace(/0+$/,"");
  if (tail) ps.push(["decimal",locale==="de-DE"?",":"."],["fraction",tail]);
  ps.push(["exponentSeparator","E"]);
  if (e<0) ps.push(["exponentMinusSign","-"]);
  ps.push(["exponentInteger",String(Math.abs(e))]);
  return ps;
}

function records(path,values) {
  const locale=path.slice(-8,-3),parts=path.includes("/formatToParts/");
  return values.flatMap(x=>["engineering","scientific"].map(notation=>({
    locale,options:{notation},
    info:{notation,style:"decimal",signDisplay:"auto",minimumFractionDigits:0,maximumFractionDigits:3},
    calls:[{x,expect:expected(locale,notation,x),message:parts ? x+" - "+notation : undefined}]
  })));
}

export function preflightIntlExponent(ctx,path) {
  calibrate(ctx,path,records(path,[0.0123,12500,-Infinity,NaN]));
}

export function traceIntlExponent(ctx,script,path) {
  return traceNumberRows(ctx,script,path,records(path,argumentsList),path.includes("/formatToParts/"));
}
