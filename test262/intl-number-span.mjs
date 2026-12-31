import assert from "node:assert/strict";
import {hookNumberUnit,unitOptions} from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/prototype/formatRange/en-US.js","9304d9b38b784196f6b380e5288e036d63897b63a329eed3e539dcd263eb2f53"],
  ["test/intl402/NumberFormat/prototype/formatRange/pt-PT.js","1da83ee11a8a2b80f4796b0ce849c785671a2f3c08908d0da7bfae729cbd73f4"],
  ["test/intl402/NumberFormat/prototype/formatRangeToParts/en-US.js","9d09322cec99cd31f8cf84c39100bee8d01b8aaabd9e5abb352d9eb4080c9ba0"]
]);
const parts=path=>path.includes("/formatRangeToParts/");
const portugal=path=>path.endsWith("/pt-PT.js");
export const intlNumberSpanSite=path=>paths.has(path);
export const intlNumberSpanProfile=path=>!paths.has(path)?undefined:
  parts(path)?"intlNumberSpanParts":"intlNumberSpan";

export function intlNumberSpanMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlNumberSpanProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  const includes=parts(path)?["propertyHelper.js"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-v3"],includes,
      ["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

const approx=n=>[["approximatelySign","~","shared"],["currency","$","shared"],["integer",n,"shared"]];
const separate=(x,y)=>[["currency","$","startRange"],["integer",x,"startRange"],
  ["literal"," – ","shared"],["currency","$","endRange"],["integer",y,"endRange"]];
const fields=["type","value","source"];
function options(path) {
  const pt=portugal(path),locale=pt?"pt-PT":"en-US",currency=pt?"EUR":"USD";
  const whole={style:"currency",currency,maximumFractionDigits:0};
  const signed={style:"currency",currency,signDisplay:"always"};
  return {locale,whole,signed,pt};
}
function settings(nf,locale,bag,path) {
  const ro=nf.resolvedOptions();
  const width=bag?.signDisplay?2:0;
  const want={locale,numberingSystem:"latn",style:bag?"currency":"decimal",
    roundingMode:"halfExpand",signDisplay:bag?.signDisplay??"auto",useGrouping:"auto",
    minimumFractionDigits:width,maximumFractionDigits:bag?width:3};
  if(bag) Object.assign(want,{currency:bag.currency,currencyDisplay:"symbol",currencySign:"standard"});
  for(const [k,v] of Object.entries(want)) assert.equal(ro[k],v,path+" "+k);
}
function fresh(seen,x,path) {
  assert.ok(!seen.has(x),path);
  seen.add(x);
}
function array(ctx,x,n,path,seen) {
  fresh(seen,x,path);
  assert.ok(Array.isArray(x),path);
  assert.equal(Object.getPrototypeOf(x),ctx.Array.prototype,path);
  assert.equal(x.length,n,path);
}
function records(ctx,actual,expected,path,seen) {
  array(ctx,actual,expected.length,path,seen);
  for(const [i,row] of expected.entries()) {
    const p=actual[i];
    fresh(seen,p,path);
    assert.equal(Object.getPrototypeOf(p),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(p),fields,path);
    for(const [k,key] of fields.entries())
      assert.deepEqual(Object.getOwnPropertyDescriptor(p,key),
        {value:row[k],writable:true,enumerable:true,configurable:true},path);
  }
}

export function preflightIntlNumberSpan(ctx,path) {
  assert.ok(paths.has(path),path);
  const {locale,whole,signed,pt}=options(path);
  const nf=new ctx.Intl.NumberFormat(locale,whole);
  settings(nf,locale,whole,path);
  if(parts(path)) {
    const seen=new Set();
    records(ctx,nf.formatRangeToParts(4.1,7.9),separate("4","8"),path,seen);
    records(ctx,nf.formatRangeToParts(5.8,6.2),approx("6"),path,seen);
    records(ctx,nf.formatRangeToParts(8,8),approx("8"),path,seen);
    return 80;
  }
  const sign=new ctx.Intl.NumberFormat(locale,signed),plain=new ctx.Intl.NumberFormat(locale);
  settings(sign,locale,signed,path);
  settings(plain,locale,undefined,path);
  assert.equal(nf.formatRange(4.1,7.9),pt?"4 - 8\u00a0€":"$4 – $8",path);
  assert.equal(nf.formatRange(5.8,6.2),pt?"~6\u00a0€":"~$6",path);
  assert.equal(sign.formatRange(4.1,7.9),pt?"+4,10 - 7,90\u00a0€":"+$4.10–7.90",path);
  assert.equal(plain.formatRange("1000001","1000002"),pt?
    "1\u00a0000\u00a0001 - 1\u00a0000\u00a0002":"1,000,001–1,000,002",path);
  return 4;
}

function schedule(path) {
  const {whole,signed,pt}=options(path);
  const events=[["new",whole]];
  if(parts(path)) {
    for(const [x,y,ps] of [[3,5,separate("3","5")],[1,1,approx("1")],[2.999,3.001,approx("3")]]) {
      events.push(["parts",x,y,ps],["zip",ps],["same",ps.length]);
      for(const [i,row] of ps.entries()) {
        events.push(["yield",i]);
        fields.forEach((k,j)=>events.push(["same",row[j],k+" for entry "+i]));
        events.push(["proto",i],["prototype","prototype for entry "+i]);
        fields.forEach(k=>events.push(["verify",k,i]));
      }
      events.push(["end"]);
    }
  } else {
    function check(x,y,s) { events.push(["text",x,y,s],["same",s]); }
    check(3,5,pt?"3 - 5\u00a0€":"$3 – $5");
    check(2.9,3.1,pt?"~3\u00a0€":"~$3");
    events.push(["new",signed]);
    check(2.9,3.1,pt?"+2,90 - 3,10\u00a0€":"+$2.90–3.10");
    events.push(["new",undefined]);
    const x="987654321987654321",y="987654321987654322";
    const group=s=>s.match(/.{3}/g).join(pt?"\u00a0":",");
    check(x,y,group(x)+(pt?" - ":"–")+group(y));
  }
  return events;
}

export function traceIntlNumberSpan(ctx,script,path) {
  assert.ok(paths.has(path),path);
  const {locale}=options(path),asParts=parts(path),events=schedule(path),seen=new Set();
  const undo=[],proto=ctx.Intl.NumberFormat.prototype;
  const hook=(o,k,hooks)=>hookNumberUnit(undo,o,k,hooks,path);
  let i=0,count=0,nf,actual,inside=false;
  function pop(kind) {
    const row=events[i++];
    assert.equal(row?.[0],kind,path+" event "+i);
    return row.slice(1);
  }
  function zip(fn,self,args) {
    const [ps]=pop("zip");
    assert.equal(args.length,2,path);
    assert.equal(args[0],actual,path);
    const reference=args[1],left=actual;
    records(ctx,reference,ps,path,seen);
    const it=Reflect.apply(fn,self,args);
    fresh(seen,it,path);
    const next=it.next;
    Object.defineProperty(it,"next",{configurable:true,writable:true,value:new Proxy(next,{
      apply(target,receiver,argv) {
        assert.equal(receiver,it,path);
        assert.equal(argv.length,0,path);
        const step=Reflect.apply(target,receiver,argv);
        if(step.done) {
          pop("end");
          assert.equal(step.value,undefined,path);
        } else {
          const [n]=pop("yield");
          array(ctx,step.value,3,path,seen);
          assert.equal(step.value[0],n,path);
          assert.equal(step.value[1],left[n],path);
          assert.equal(step.value[2],reference[n],path);
        }
        return step;
      }
    })});
    return it;
  }
  try {
    hook(ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      const [bag]=pop("new");
      if(asParts) hook(ctx,"zip",{apply:zip});
      assert.equal(target,ctx.Intl.NumberFormat,path);
      assert.equal(args.length,bag?2:1,path);
      assert.equal(args[0],locale,path);
      if(bag) {
        const {options,check}=unitOptions(ctx,path,args[1],bag);
        nf=Reflect.construct(fn,[locale,options],target);
        check();
      } else nf=Reflect.construct(fn,args,target);
      fresh(seen,nf,path);
      assert.equal(Object.getPrototypeOf(nf),proto,path);
      settings(nf,locale,bag,path);
      return nf;
    }});
    hook(proto,asParts?"formatRangeToParts":"formatRange",{apply(fn,self,args) {
      const [x,y,want]=pop(asParts?"parts":"text");
      assert.equal(self,nf,path);
      assert.deepEqual(Array.from(args),[x,y],path);
      actual=Reflect.apply(fn,self,args);
      if(asParts) records(ctx,actual,want,path,seen);
      else assert.equal(actual,want,path);
      return actual;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      if(!inside) {
        assert.equal(self,ctx.assert,path);
        if(events[i]?.[0]==="prototype") {
          const [label]=pop("prototype");
          assert.equal(args.length,3,path);
          assert.equal(args[0],ctx.Object.prototype,path);
          assert.equal(args[1],ctx.Object.prototype,path);
          assert.equal(args[2],label,path);
        } else {
          const [want,label]=pop("same");
          assert.deepEqual(Array.from(args),label?[want,want,label]:[want,want],path);
        }
        count++;
      }
      return Reflect.apply(fn,self,args);
    }});
    if(asParts) {
      hook(ctx.Object,"getPrototypeOf",{apply(fn,self,args) {
        if(!inside) {
          const [n]=pop("proto");
          assert.equal(self,ctx.Object,path);
          assert.equal(args.length,1,path);
          assert.equal(args[0],actual[n],path);
        }
        return Reflect.apply(fn,self,args);
      }});
      hook(ctx,"verifyProperty",{apply(fn,self,args) {
        const [key,index]=pop("verify"),entry=actual[index];
        assert.equal(args.length,3,path);
        assert.equal(args[0],entry,path);
        assert.equal(args[1],key,path);
        assert.deepEqual({...args[2]},{enumerable:true,writable:true,configurable:true},path);
        inside=true;
        try {
          const result=Reflect.apply(fn,self,args);
          assert.equal(result,true,path);
          assert.deepEqual(Reflect.ownKeys(entry),fields.slice(fields.indexOf(key)+1),path);
          count++;
          return result;
        } finally { inside=false; }
      }});
    }
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(i,events.length,path);
    assert.equal(count,asParts?80:4,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
