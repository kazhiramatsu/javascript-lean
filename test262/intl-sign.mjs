import assert from "node:assert/strict";

const files = new Map([
  ["test/intl402/NumberFormat/prototype/format/signDisplay-currency-de-DE.js","a1a261933dce831e9a8d872718858647e85e61d59141535af0cb34c65b55525a"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-currency-en-US.js","04b39091d7a80699d6032cc53e4ce4149586278a404e6b7a9d870629cdfe6438"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-currency-ja-JP.js","3c54f5d6b2ab560f55d0c8dc9f35499393a8efa15f362a3681142b7d0ce22e3d"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-currency-ko-KR.js","544cef1d373ecbaefda4581cf250bec5280704ed16538ecc64e1099443557177"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-currency-zh-TW.js","48033290f5cd3a5a6398b7cf272154b9bd457e5a91551ee286528fa4876b411b"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-de-DE.js","081911100d4979b3f00f2278e66d6cd8f3d7a22d2e98b2cb20fd6c05ac3e279f"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-en-US.js","881edfd66564c2e0d65b55dffc847171036b7bfe58083491043267b991349e29"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-ja-JP.js","c18d8c72910b32e3a5c669f1d6f986d35b72cb660b4ef97ef8c6338e6d31251b"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-ko-KR.js","e55a0130547be76a9163c11fe9eddb5427268988c8b1876ad8a82fcae7a27a85"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-negative-currency-de-DE.js","8b07710014974b0177ad31dc143adbb58db7b21e5c64cf58bcc3dac929689a0e"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-negative-currency-en-US.js","9f8a6276195931e7a7b7c769ae0dd8b3bf1e0a5032927701985446683eba3e3b"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-negative-currency-ja-JP.js","5952eee3f1e276c142cf9315a8c502104fccdb75ab8b40f83304fec4d5d3b7c0"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-negative-currency-ko-KR.js","19dfa16fae2d5c25bf64c0e37748b028ad9f4592376aa3b7d6b058b66c8ebc5b"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-negative-currency-zh-TW.js","de4ff6f4a9a6685f0def68ece479d24cebbc4a0c550fdf057ee5ec78842d0fe2"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-negative-de-DE.js","e5f2622e496191e864361100fd8ef52a8606ed29eb88d7cd4d8cd83a27c5f174"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-negative-en-US.js","0c57dcc79fec9f8657c28b3f153fe39b420d25a5520c77235cb0bf22c0d67515"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-negative-ja-JP.js","f65cf35470ca3811d36b8f265c7553f6d0ae61464001b8420055c75334da7074"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-negative-ko-KR.js","b25fc4e14a5fae702ad00365cfa2adbf90c6dc8b2490ecc79b551d4d7995a45e"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-negative-zh-TW.js","111ce2bbedbafedd2955f13a87a55e381f695e9638dbd251450504a07a2139b7"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-rounding.js","3264d6271cb9945e89bdddf4ae25f67914aad84287e74db5a6cabe369e1b04a6"],
  ["test/intl402/NumberFormat/prototype/format/signDisplay-zh-TW.js","f209d186ba5cbf3b13ff9db52c4e67559320fb3b581324be4cd315be8e5db140"]
]);
export const intlSignSite = path => files.has(path);
export const intlSignMetadata = (row,profile) => signMetadata(row,profile,files,"intlSign");

export function signMetadata(row,profile,paths,kind) {
  const {path} = row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,kind,path);
  assert.equal(row.sha256,paths.get(path),path);
  const feature = path.includes("signDisplay-negative-") ?
    "Intl.NumberFormat-v3" : "Intl.NumberFormat-unified";
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[feature],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const fixed = [-987,-0.0001,-0,0,0.0001,987];
const words = ["negative","negativeNearZero","negativeZero","zero","positiveNearZero","positive"];
export function signPlan(path) {
  const suffix = path.slice(path.lastIndexOf("/")+1);
  if (suffix === "signDisplay-rounding.js") return {
    locale:"en-US",currency:false,round:true,modes:["exceptZero"],xs:[0.01,-0.01],count:2};
  const [,negative,accounting,locale] =
    /^signDisplay-(negative-)?(currency-)?(de-DE|en-US|ja-JP|ko-KR|zh-TW)\.js$/.exec(suffix);
  const modes = negative ? ["negative"] : ["auto","always","never","exceptZero"];
  const xs = accounting ? fixed : [-Infinity,...fixed,Infinity,NaN];
  return {locale,currency:!!accounting,round:false,modes,xs,count:modes.length*xs.length};
}

function options({currency,round},signDisplay) {
  if (currency) return {style:"currency",currency:"USD",currencySign:"accounting",signDisplay};
  if (round) return {maximumFractionDigits:1,signDisplay};
  return {signDisplay};
}
function resolved(fmt,plan,mode,path) {
  const info = fmt.resolvedOptions();
  const {locale,currency,round} = plan;
  const bounds = currency ? [2,2] : [0,round ? 1 : 3];
  assert.deepEqual([info.locale,info.numberingSystem,info.style,info.signDisplay,
    info.minimumIntegerDigits,info.minimumFractionDigits,info.maximumFractionDigits,info.notation,
    info.roundingMode,info.roundingIncrement,info.trailingZeroDisplay],
    [locale,"latn",currency ? "currency" : "decimal",mode,1,...bounds,
      "standard","halfExpand",1,"auto"],path);
  if (currency) {
    assert.deepEqual([info.currency,info.currencyDisplay],["USD","symbol"],path);
    // V8 in Node 25.2.1 reports "standard" for hidden signs. The Scripts
    // observe the formatted result only. Check the accounting constructor
    // option separately and retain exact part-by-part comparisons.
    assert.ok(info.currencySign === "accounting" ||
      mode === "never" && info.currencySign === "standard",path);
  }
}

// Only the finitely many admitted magnitudes are represented. Control
// magnitudes exercise three ungrouped digits and a nonzero fraction.
function expect(plan,mode,x) {
  const {locale,currency,round} = plan, de = locale === "de-DE";
  const us = ["ko-KR","zh-TW"].includes(locale) ? "US$" : "$";
  const neg = x < 0 || Object.is(x,-0);
  const value = Math.abs(x);
  const zero = Number.isNaN(x) || [0,0.01,0.0001].includes(value);
  const minus = neg && (["auto","always"].includes(mode) ||
    (!zero && ["exceptZero","negative"].includes(mode)));
  const plus = !neg && (mode === "always" || (!zero && mode === "exceptZero"));
  const bracket = minus && currency && !de;
  const ps = [];
  if (plus) ps.push(["plusSign","+"]);
  if (bracket) ps.push(["literal","("]);
  else if (minus) ps.push(["minusSign","-"]);
  if (currency && !de) ps.push(["currency",us]);
  if (Number.isNaN(x)) ps.push(["nan",locale === "zh-TW" ? "非數值" : "NaN"]);
  else if (value === Infinity) ps.push(["infinity","∞"]);
  else {
    ps.push(["integer",zero ? "0" : value === 987 ? "987" : "125"]);
    if (currency || value === 125.36) {
      ps.push(["decimal",de ? "," : "."],["fraction",value === 125.36 ? (round ? "4" : "36") : "00"]);
    }
  }
  if (currency && de) ps.push(["literal","\u00a0"],["currency",us]);
  if (bracket) ps.push(["literal",")"]);
  return ps;
}
function text(ps) {return ps.map(pair=>pair[1]).join("");}
export function checkSignPieces(ctx,out,ps,path,seen) {
  assert.ok(Array.isArray(out),path);
  assert.equal(Object.getPrototypeOf(out),ctx.Array.prototype,path);
  assert.equal(out.length,ps.length,path);
  if (seen) {
    assert.ok(!seen.has(out),path);
    seen.add(out);
  }
  ps.forEach(([type,value],i)=>{
    const obj = out[i];
    assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
    if (seen) {
      assert.ok(!seen.has(obj),path);
      seen.add(obj);
    }
    assert.deepEqual(Reflect.ownKeys(obj),["type","value"],path);
    for (const [key,want] of [["type",type],["value",value]]) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(obj,key),
        {value:want,writable:true,enumerable:true,configurable:true},path);
    }
  });
}

export function preflightIntlSign(ctx,path) {
  const plan=signPlan(path);
  for (const mode of ["never","always"]) {
    const fmt=new ctx.Intl.NumberFormat(plan.locale,options(plan,mode));
    resolved(fmt,plan,mode,path);
    const controls=plan.currency || plan.round ? [-125.36,125.36] :
      [-125.36,125.36,-Infinity,NaN];
    for (const x of controls) {
      const expected=expect(plan,mode,x);
      checkSignPieces(ctx,fmt.formatToParts(x),expected,path);
      assert.equal(fmt.format(x),text(expected),path);
    }
  }
}
function label(plan,mode,i,parts) {
  if (plan.round) return;
  if (plan.currency) return parts ? words[i] : undefined;
  const x=plan.xs[i], raw=Object.is(x,-0) ? "-0" : String(x);
  return parts || mode!=="negative" ? raw+" ("+mode+")" : raw;
}
export function traceIntlSign(ctx,script,path,parts=false) {
  const plan=signPlan(path), {modes,xs,locale,count}=plan, undo=[];
  const proto=ctx.Intl.NumberFormat.prototype, instances=new Set(), captures=new Set();
  const objects=new Set();
  let receiver,mode,index=0,position=0,lookups=0,cache,original;
  const checks=[];
  function patch(obj,key,handler,field="value") {
    const desc=Object.getOwnPropertyDescriptor(obj,key);
    const wrapped=new Proxy(desc[field],handler);
    Object.defineProperty(obj,key,{...desc,[field]:wrapped});
    undo.unshift(()=>Object.defineProperty(obj,key,desc));
    return wrapped;
  }
  function call(fn,self,args) {
    assert.equal(self,receiver,path);
    assert.equal(args.length,1,path);
    assert.equal(checks.length,0,path);
    assert.ok(position<xs.length,path);
    const x=xs[position];
    assert.ok(Object.is(args[0],x),path);
    const ps=expect(plan,mode,x),msg=label(plan,mode,position,parts);
    const out=Reflect.apply(fn,self,args);
    if (parts) {
      checkSignPieces(ctx,out,ps,path,objects);
      checks.push([true,true,msg+": expected is Array"],[true,true,msg+": actual is Array"],
        [ps.length,ps.length,msg+": length"]);
      ps.forEach(([t,v],i)=>{
        checks.push([t,t,msg+": parts["+i+"].type"],[v,v,msg+": parts["+i+"].value"]);
      });
    } else {
      const value=text(ps);
      assert.equal(out,value,path);
      checks.push(msg===undefined ? [value,value] : [value,value,msg]);
    }
    index++;
    position++;
    return out;
  }
  try {
    const ctor=patch(ctx.Intl,"NumberFormat",{construct(fn,args,target){
      assert.equal(target,ctor,path);
      assert.equal(checks.length,0,path);
      assert.equal(position,receiver ? xs.length : 0,path);
      mode=modes[instances.size];
      assert.ok(mode,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],locale,path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual(Object.entries(args[1]),Object.entries(options(plan,mode)),path);
      receiver=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(receiver),proto,path);
      assert.ok(!instances.has(receiver),path);
      instances.add(receiver);
      resolved(receiver,plan,mode,path);
      cache=original=undefined;
      position=0;
      return receiver;
    }});
    if (parts) patch(proto,"formatToParts",{apply:call});
    else patch(proto,"format",{apply(fn,self,args) {
      assert.equal(self,receiver,path);
      assert.equal(args.length,0,path);
      assert.equal(lookups++,index,path);
      const bound=Reflect.apply(fn,self,args);
      if (!cache) {
        assert.equal(typeof bound,"function",path);
        assert.equal(Object.getPrototypeOf(bound),ctx.Function.prototype,path);
        assert.ok(!captures.has(bound),path);
        captures.add(bound);
        original=bound;
        cache=new Proxy(bound,{apply:call});
      } else assert.equal(bound,original,path);
      return cache;
    }},"get");
    patch(ctx.assert,"sameValue",{apply(fn,self,args){
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),checks.shift(),path);
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.equal(checks.length,0,path);
    assert.equal(index,count,path);
    assert.equal(instances.size,modes.length,path);
    assert.equal(lookups,parts ? 0 : count,path);
    assert.equal(captures.size,parts ? 0 : modes.length,path);
    return index;
  } finally { for(const restore of undo) restore(); }
}
