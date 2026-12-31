import assert from "node:assert/strict";
import {hookNumberUnit,unitOptions} from "./intl-number-unit.mjs";
import {checkSignPieces} from "./intl-sign.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/prototype/formatToParts/percent-en-US.js","12a2ce73c09a60a491540880422b8dee7e081c462730c04f9978d5bef3291358"],
  ["test/intl402/NumberFormat/prototype/formatToParts/significant-digits-rounding-magnitude-en-US.js","ac7e6919b02fb58b071539cea11777ef17444b17067e95973e57f4800c6de0fd"]
]);
const deep=path=>path.endsWith("/significant-digits-rounding-magnitude-en-US.js");
export const intlPrecisionPartsSite=path=>paths.has(path);
export const intlPrecisionPartsProfile=path=>!paths.has(path)?undefined:
  deep(path)?"intlPrecisionPartsDeep":"intlPrecisionParts";

export function intlPrecisionPartsMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlPrecisionPartsProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  const includes=deep(path)?["deepEqual.js"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],deep(path)?[]:["Intl.NumberFormat-unified"],includes,
      ["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

// Split a signed, already rounded reference spelling into observable parts.
function digits(s,style) {
  const ps=[];
  if(s.startsWith("-")) { ps.push(["minusSign","-"]);s=s.slice(1); }
  const [whole,fraction]=s.split(".");
  for(const [i,group] of whole.split(",").entries()) {
    if(i) ps.push(["group",","]);
    ps.push(["integer",group]);
  }
  if(fraction) ps.push(["decimal","."],["fraction",fraction]);
  if(style) ps.push([style==="unit"?"unit":"percentSign","%"]);
  return ps;
}

function plan(path) {
  assert.ok(paths.has(path),path);
  const groups=deep(path)?[
    [{maximumSignificantDigits:3},[[999.9,"1,000"],[-999.9,"-1,000"],[999999.9,"1,000,000"],
      [9.999,"10"],[0.9999,"1"]]],
    [{minimumSignificantDigits:3,maximumSignificantDigits:3},[[9.999,"10.0"],[0.9999,"1.00"],[99.99,"100"]]],
    [{maximumSignificantDigits:1},[[0.96,"1"],[9.6,"10"],[96,"100"],[996,"1,000"],[0.096,"0.1"]]]
  ]:[
    [{style:"percent"},[[-123,"-12,300"]]],
    [{style:"unit",unit:"percent"},[[-123,"-123"]]]
  ];
  const events=[];
  for(const [record,rows] of groups) {
    const [key]=Object.keys(record);
    events.push(["construct",record]);
    for(const [x,s] of rows) {
      const ps=digits(s,record.style);
      const label=deep(path)?x+" with "+key+" "+record[key]+" is '"+s+"'":
        record.unit?"unit":"style";
      events.push(["parts",x,ps],["compare",label,ps]);
      if(!deep(path)) {
        events.push(["same",true,label+": expected is Array"],["same",true,label+": actual is Array"],
          ["same",ps.length,label+": length"]);
        ps.forEach(([type,value],i)=>{
          const head=label+": parts["+i+"].";
          events.push(["same",type,head+"type"],["same",value,head+"value"]);
        });
      }
    }
  }
  return events;
}
function settings(nf,bag,path) {
  const ro=nf.resolvedOptions();
  const want={locale:"en-US",numberingSystem:"latn",style:bag.style??"decimal",useGrouping:"auto",
    roundingMode:"halfExpand",signDisplay:"auto",minimumIntegerDigits:1,notation:"standard"};
  if(bag.unit) Object.assign(want,{unit:"percent",unitDisplay:"short"});
  if(bag.maximumSignificantDigits) Object.assign(want,{
    minimumSignificantDigits:bag.minimumSignificantDigits??1,
    maximumSignificantDigits:bag.maximumSignificantDigits});
  else Object.assign(want,{minimumFractionDigits:0,maximumFractionDigits:bag.style==="unit"?3:0});
  for(const [k,v] of Object.entries(want)) assert.equal(ro[k],v,path+" "+k);
}

export function preflightIntlPrecisionParts(ctx,path) {
  assert.ok(paths.has(path),path);
  const checks=deep(path)?[
    [{maximumSignificantDigits:3},9999.95,"10,000"],
    [{minimumSignificantDigits:3,maximumSignificantDigits:3},19.98,"20.0"],
    [{maximumSignificantDigits:1},0.0089,"0.009"]
  ]:[
    [{style:"percent"},-34.7,"-3,470"],
    [{style:"unit",unit:"percent"},-34.7,"-34.7"]
  ];
  for(const [bag,x,s] of checks) {
    const nf=new ctx.Intl.NumberFormat("en-US",bag);
    settings(nf,bag,path);
    const ps=digits(s,bag.style);
    checkSignPieces(ctx,nf.formatToParts(x),ps,path);
    assert.equal(nf.format(x),ps.map(p=>p[1]).join(""),path);
  }
  return deep(path)?13:22;
}

export function traceIntlPrecisionParts(ctx,script,path) {
  const events=plan(path),undo=[],seen=new Set();
  const hook=(o,k,hooks)=>hookNumberUnit(undo,o,k,hooks,path);
  const proto=ctx.Intl.NumberFormat.prototype;
  let i=0,count=0,nf,actual,helper=false;
  function pop(kind) {
    const event=events[i++];
    assert.equal(event?.[0],kind,path+" event "+i);
    return event.slice(1);
  }
  function compare(fn,self,args) {
    const [label,expected]=pop("compare");
    assert.equal(args.length,3,path);
    assert.equal(args[0],actual,path);
    assert.equal(args[2],label,path);
    checkSignPieces(ctx,args[1],expected,path,seen);
    if(deep(path)) {
      assert.equal(self,ctx.assert,path);
      count++;
    }
    return Reflect.apply(fn,self,args);
  }
  try {
    if(deep(path)) hook(ctx.assert,"deepEqual",{apply:compare});
    else hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      const [v,msg]=pop("same");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[v,v,msg],path);
      count++;
      return Reflect.apply(fn,self,args);
    }});
    hook(ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      const [bag]=pop("construct");
      if(!deep(path)&&!helper) {
        // Script declaration instantiation has installed the helper.
        hook(ctx,"verifyFormatParts",{apply:compare});
        helper=true;
      }
      assert.equal(target,ctx.Intl.NumberFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en-US",path);
      const {options,check}=unitOptions(ctx,path,args[1],bag);
      nf=Reflect.construct(fn,[args[0],options],target);
      check();
      assert.ok(!seen.has(nf),path);
      seen.add(nf);
      assert.equal(Object.getPrototypeOf(nf),proto,path);
      settings(nf,bag,path);
      return nf;
    }});
    hook(proto,"formatToParts",{apply(fn,self,args) {
      const [x,ps]=pop("parts");
      assert.equal(self,nf,path);
      assert.deepEqual(Array.from(args),[x],path);
      actual=Reflect.apply(fn,self,args);
      checkSignPieces(ctx,actual,ps,path,seen);
      return actual;
    }});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(i,events.length,path);
    assert.equal(count,deep(path)?13:22,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
