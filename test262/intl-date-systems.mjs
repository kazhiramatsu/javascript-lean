import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/casing-numbering-system-calendar-options.js","e103ce85abf305886c9a5d19bd7f7b6b35bed3d939b3423313229b6fdfedf71f"],
  ["test/intl402/DateTimeFormat/numbering-system-calendar-options.js","ae044fc7fa387fa1952b1e2350a25a9f39ddc1b6a02c0159983904f460fe8bf8"]
]);
const casing=path=>path.endsWith("/casing-numbering-system-calendar-options.js");
const axes=[
  ["nu","numberingSystem",["latn","arab"],["lATn","Arab"],"Numbering system"],
  ["ca","calendar",["gregory","chinese"],["Gregory","CHINESE"],"Calendar"],
];
export const intlDateSystemsSite=path=>files.has(path);
export function intlDateSystemsMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,casing(path)?"intlDateSystemsCasing":"intlDateSystems",path);
  const features=casing(path)?["Array.prototype.includes"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,["testIntl.js"],["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

function environment(ctx,path) {
  const C=ctx.Intl.DateTimeFormat;
  const base=new C().resolvedOptions().locale;
  assert.ok(["en","en-US","en-GB","de","de-DE"].includes(base),path+" "+base);
  assert.equal(ctx.getLocaleBaseName(base),base,path);
  assert.equal(new C([base]).resolvedOptions().locale,base,path);
  for(const [k,prop,values] of axes) for(const x of values) {
    const locale=base+"-u-"+k+"-"+x;
    const opts=new C(locale).resolvedOptions();
    assert.deepEqual([opts.locale,opts[prop]],[locale,x],path+" active "+locale);
  }
  return base;
}

export function preflightIntlDateSystems(ctx,path) {
  assert.ok(files.has(path),path);
  environment(ctx,path);
  return casing(path)?4:8;
}

function events(path,base) {
  const plan=[["make"],["read","locale",base],["base",base]];
  const request=(locale,k,v,bag)=>plan.push(["make",locale,bag],["read",k,v]);
  for(const [k,prop,values,mixed,label] of axes) {
    const tag=x=>base+"-u-"+k+"-"+x;
    plan.push(["filter",values]);
    for(const x of values) request(tag(x),prop,x);
    plan.push(["filtered",values]);
    if(casing(path)) {
      for(const [i,x] of values.entries()) {
        plan.push(["includes",values,x]);
        request(tag(mixed[i]),prop,x);
        plan.push(["same",x,label+" option should be in lower case"]);
      }
    }
  }
  if(casing(path)) return plan;
  for(const [k,prop,values] of axes) {
    const tag=x=>base+"-u-"+k+"-"+x;
    for(const [i,x] of values.entries()) {
      request([base],prop,x,{[prop]:x});
      plan.push(["indexOf",values.slice(0,i),x],["push",values.slice(0,i),x]);
    }
    for(const x of values) {
      request([tag(x)],prop,x);
      plan.push(["same",x,"Property "+prop+" couldn't be set through locale extension key "+k+"."]);
    }
    for(const x of values) {
      const y=values.findLast(candidate=>candidate!==x);
      request([tag(y)],prop,x,{[prop]:x});
      plan.push(["same",x,"Options value for property "+prop+" doesn't override locale extension key "+k+"."]);
    }
  }
  return plan;
}

export function traceIntlDateSystems(ctx,script,path) {
  assert.ok(files.has(path),path);
  const C=ctx.Intl.DateTimeFormat,undo=[],fresh=new Set(),plan=events(path,environment(ctx,path));
  let outstanding=false,checked=0,cursor=0,last,filtered;
  const hook=(obj,key,h)=>hookNumberUnit(undo,obj,key,h,path);
  function next(name) {
    assert.equal(outstanding,false,path+" unresolved result");
    const row=plan[cursor++];
    assert.equal(row?.[0],name,path+" at "+cursor);
    return row;
  }
  function allocated(o,proto) {
    assert.equal(Object.getPrototypeOf(o),proto,path);
    assert.ok(!fresh.has(o),path);
    fresh.add(o);
  }
  function own(o,k,value) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),
      {value,writable:true,enumerable:true,configurable:true},path+" "+k);
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      const [,tag,bag]=next("make");
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,tag===undefined?0:bag===undefined?1:2,path);
      if(Array.isArray(tag)) {
        allocated(args[0],ctx.Array.prototype);
        assert.deepEqual(Array.from(args[0]),tag,path);
      } else if(tag!==undefined) assert.equal(args[0],tag,path);
      const values=Array.from(args);
      let checked;
      if(bag) {
        allocated(values[1],ctx.Object.prototype);
        checked=checkedDateOptions(ctx,path,values[1],bag);
        values[1]=checked.proxy;
      }
      last=Reflect.construct(fn,values,target);
      if(checked) checked.at(dateOptionKeys.length);
      allocated(last,C.prototype);
      return last;
    }});
    hook(C.prototype,"resolvedOptions",{apply(fn,self,args) {
      const [,k,v]=next("read");
      assert.equal(self,last,path);
      assert.equal(args.length,0,path);
      const record=Reflect.apply(fn,self,args);
      allocated(record,ctx.Object.prototype);
      own(record,k,v);
      outstanding=true;
      return new Proxy(record,{get(o,key,r) {
        assert.ok(outstanding,path);
        assert.equal(key,k,path);
        outstanding=false;
        return Reflect.get(o,key,r);
      }});
    }});
    hook(ctx,"getLocaleBaseName",{apply(fn,self,args) {
      const [,base]=next("base");
      assert.deepEqual(Array.from(args),[base],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,base,path);
      return result;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      const [,x,message]=next("same");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[x,x,message],path);
      const result=Reflect.apply(fn,self,args);
      checked++;
      return result;
    }});
    hook(ctx.Array.prototype,"filter",{apply(fn,self,args) {
      const [,values]=next("filter");
      allocated(self,ctx.Array.prototype);
      assert.deepEqual(Array.from(self),values,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"function",path);
      const out=Reflect.apply(fn,self,args);
      const [,expected]=next("filtered");
      allocated(out,ctx.Array.prototype);
      assert.deepEqual(Array.from(out),expected,path);
      filtered=out;
      return out;
    }});
    for(const method of casing(path)?["includes"]:["indexOf","push"]) {
      hook(ctx.Array.prototype,method,{apply(fn,self,args) {
        const [,values,value]=next(method);
        assert.equal(Object.getPrototypeOf(self),ctx.Array.prototype,path);
        if(method==="includes") assert.equal(self,filtered,path);
        assert.deepEqual(Array.from(self),values,path);
        assert.deepEqual(Array.from(args),[value],path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,method==="includes"?true:method==="indexOf"?-1:values.length+1,path);
        if(method==="push") assert.deepEqual(Array.from(self),[...values,value],path);
        return out;
      }});
    }
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(cursor,plan.length,path);
    assert.equal(outstanding,false,path);
    assert.equal(checked,casing(path)?4:8,path);
    return checked;
  } finally {
    for(const restore of undo) restore();
  }
}
