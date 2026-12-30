import assert from "node:assert/strict";
import { hookNumberUnit, unitOptions } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/prototype/format/format-negative-numbers.js","7529ae814d115fea00fd80606c220d5b64dc3bd07ca0267969f02c64c867686b"],
  ["test/intl402/NumberFormat/prototype/format/percent-formatter.js","b3089d4072486903666a9d733e067f51a44e217d9bfc169e294bac030d929403"],
  ["test/intl402/NumberFormat/prototype/format/value-decimal-string.js","faa87183e23cacfbf4b5240ac25a88ffd826cf01d9a9d5e25443401e6229072e"]
]);
const precise=path=>path.endsWith("/value-decimal-string.js");
const percent=path=>path.endsWith("/percent-formatter.js");
export const intlPlainNumberSite=path=>paths.has(path);
export const intlPlainNumberProfile=path=>paths.has(path)?"intlPlainNumber":undefined;
export function intlPlainNumberMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlPlainNumberProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  const features=precise(path)?["Intl.NumberFormat-v3"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// The precise script supplies an explicit locale and does not rely on
// the default language. Locale data is an independent host premise.
export function plainEnglish(ctx,path,explicit=false,pct=false) {
  const C=ctx.Intl.NumberFormat;
  const f=explicit?new C("en-US",{maximumFractionDigits:20}):new C();
  const o=f.resolvedOptions();
  if(explicit) assert.equal(o.locale,"en-US",path);
  else assert.ok(["en","en-US","en-GB"].includes(o.locale),path+" "+o.locale);
  assert.deepEqual([o.numberingSystem,o.style,o.minimumIntegerDigits,o.minimumFractionDigits,
    o.maximumFractionDigits,o.signDisplay,o.roundingMode,o.useGrouping],
    ["latn","decimal",1,0,explicit?20:3,"auto","halfExpand","auto"],path);
  assert.equal(f.format(-9876543.125),"-9,876,543.125",path);
  assert.equal(f.format(1000),"1,000",path);
  if(pct) {
    const f=new C(undefined,{style:"percent"});
    const z=f.resolvedOptions();
    assert.deepEqual([z.locale,z.numberingSystem,z.style,z.minimumFractionDigits,
      z.maximumFractionDigits,z.signDisplay,z.roundingMode,z.useGrouping],
      [o.locale,"latn","percent",0,0,"auto","halfExpand","auto"],path);
    assert.equal(f.format(-43.125),"-4,313%",path);
  }
}

export function preflightIntlPlainNumber(ctx,path) {
  assert.ok(paths.has(path),path);
  plainEnglish(ctx,path,precise(path),percent(path));
  return precise(path)?6:2;
}

// Supply callbacks for a second realm only. Check actual receiver and
// bound-function identity across all accesses before invoking the hook.
export function hookPlainNumber(ctx,path,undo,callbacks) {
  const C=ctx.Intl.NumberFormat;
  const d=Object.getOwnPropertyDescriptor(C.prototype,"format");
  const instances=[], functions=[], wrappers=[];
  hookNumberUnit(undo,ctx.Intl,"NumberFormat",{construct(fn,args,target) {
    assert.equal(target,ctx.Intl.NumberFormat,path);
    const [tag,bag]=callbacks.construct(instances.length);
    assert.equal(args.length,bag?2:0,path);
    let finish;
    if(bag) {
      assert.equal(args[0],tag,path);
      const {options,check}=unitOptions(ctx,path,args[1],bag);
      args[1]=options;
      finish=check;
    }
    const obj=Reflect.construct(fn,args,target);
    if(finish) finish();
    assert.equal(Object.getPrototypeOf(obj),C.prototype,path);
    assert.ok(!instances.includes(obj),path);
    instances.push(obj);
    return obj;
  },apply(){assert.fail(path+" expected new");}},path);
  assert.equal(typeof d?.get,"function",path);
  Object.defineProperty(C.prototype,"format",{...d,get:new Proxy(d.get,{apply(fn,self,args) {
    assert.equal(args.length,0,path);
    const i=instances.indexOf(self);
    assert.ok(i>=0,path);
    callbacks.get(i);
    const bound=Reflect.apply(fn,self,args);
    assert.equal(typeof bound,"function",path);
    if(functions[i]) assert.equal(functions[i],bound,path);
    else {
      assert.ok(!functions.includes(bound),path);
      functions[i]=bound;
      wrappers[i]=new Proxy(bound,{apply(target,self,args) {
        assert.equal(self,instances[i],path);
        assert.equal(args.length,1,path);
        const verify=callbacks.call(i,args[0]);
        const text=Reflect.apply(target,self,args);
        assert.equal(typeof text,"string",path);
        verify(text);
        return text;
      }});
    }
    return wrappers[i];
  }})});
  undo.unshift(()=>Object.defineProperty(C.prototype,"format",d));
}

function events(path) {
  const xs=[];
  const make=(i,...args)=>xs.push(["construct",i,...args]);
  const call=(i,x,y)=>xs.push(["get",i],["call",i,x,y]);
  if(precise(path)) {
    make(0,"en-US",{maximumFractionDigits:20});
    for(const [x,expected] of [["100000","100,000"],["1.0000000000000001","1.0000000000000001"],
      ["987654321987654321","987,654,321,987,654,321"]]) {
      for(const sign of ["","-"]) {
        call(0,sign+x,sign+expected);
        xs.push(["sameValue",sign+expected,sign+expected]);
      }
    }
  } else if(percent(path)) {
    make(0);
    make(1,undefined,{style:"percent"});
    call(0,20,"20");
    call(1,0.2,"20%");
    xs.push(["indexOf","20%","20",0],["notSameValue",0,-1]);
    call(1,0.011,"1%");
    call(1,0.02,"2%");
    xs.push(["notSameValue","1%","2%"]);
  } else {
    make(0);
    for(const n of [1,0]) {
      call(0,n,String(n));
      call(0,-n,"-"+n);
      xs.push(["notSameValue",String(n),"-"+n]);
    }
  }
  return xs;
}

export function traceIntlPlainNumber(ctx,script,path) {
  const expected=preflightIntlPlainNumber(ctx,path), plan=events(path), undo=[];
  let cursor=0,count=0;
  function next(kind) {
    const row=plan[cursor++];
    assert.equal(row?.[0],kind,path+" event "+cursor);
    return row.slice(1);
  }
  try {
    hookPlainNumber(ctx,path,undo,{
      construct(i) {
        const [idx,...options]=next("construct");
        assert.equal(i,idx,path);
        return options;
      },
      get(i) { assert.deepEqual(next("get"),[i],path); },
      call(i,x) {
        const [idx,input,out]=next("call");
        assert.deepEqual([i,x],[idx,input],path);
        return value=>assert.equal(value,out,path);
      }
    });
    if(percent(path)) hookNumberUnit(undo,ctx.String.prototype,"indexOf",{apply(fn,self,args) {
      const [s,q,j]=next("indexOf");
      assert.deepEqual([self,...args],[s,q],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,j,path);
      return result;
    }},path);
    const name=precise(path)?"sameValue":"notSameValue";
    hookNumberUnit(undo,ctx.assert,name,{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,precise(path)?2:3,path);
      if(!precise(path)) assert.equal(typeof args[2],"string",path);
      assert.deepEqual([args[0],args[1]],next(name),path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,undefined,path);
      count++;
      return result;
    }},path);
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(cursor,plan.length,path);
    assert.equal(count,expected,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
