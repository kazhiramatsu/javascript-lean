import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/casing-numbering-system-options.js","4ce8b80ad92503d90fba1ca05e33d8da85cc2fb1f6952cbdcc8bf68671c417cc"],
  ["test/intl402/NumberFormat/numbering-system-options.js","75482395190beac034bd17f5216d9ee73386ee0ba3c7d1bb955c8440d10d556b"]
]);
const casing=path=>path.endsWith("/casing-numbering-system-options.js");
export const intlSystemChoiceSite=path=>paths.has(path);
export const intlSystemChoiceProfile=path=>paths.has(path)?
  (casing(path)?"intlSystemChoiceIncludes":"intlSystemChoice"):undefined;
export function intlSystemChoiceMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlSystemChoiceProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  const features=casing(path)?["Array.prototype.includes"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,["testIntl.js"],["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

const candidates=["latn","arab"];
const mixed={latn:"lATn",arab:"Arab"};
function environment(ctx,path) {
  assert.ok(paths.has(path),path);
  const C=ctx.Intl.NumberFormat;
  const {locale:base,numberingSystem:fallback}=new C().resolvedOptions();
  assert.ok(["en","en-US","en-GB","de","de-DE"].includes(base),path+" "+base);
  assert.equal(ctx.getLocaleBaseName(base),base,path);
  const plain=new C([base]).resolvedOptions();
  assert.equal(plain.locale,base,path);
  assert.equal(plain.numberingSystem,fallback,path);
  const active=[];
  for(const nu of candidates) {
    const locale=base+"-u-nu-"+nu;
    const options=new C(locale).resolvedOptions();
    const yes=options.numberingSystem===nu;
    if(yes) active.push(nu);
    assert.equal(options.numberingSystem,yes?nu:fallback,path);
    assert.equal(options.locale,yes?locale:base,path);
  }
  assert.ok(active.length>0,path+" no active numbering system");
  const count=active.length+(casing(path)||active.length<2?0:active.length);
  return {base,fallback,active,count};
}
export const preflightIntlSystemChoice=(ctx,path)=>environment(ctx,path).count;

function events(path,{base,fallback,active}) {
  const plan=[["make"],["read","locale",base],["base",base]];
  const request=(tag,nu,bag)=>plan.push(["make",tag,bag],["read","numberingSystem",nu]);
  const withNu=x=>base+"-u-nu-"+x;
  for(const x of candidates) request(withNu(x),active.includes(x)?x:fallback);
  if(casing(path)) {
    for(const x of active) {
      request(withNu(mixed[x]),x);
      plan.push(["same",x,"Numbering system option should be in lower case"]);
    }
    return plan;
  }
  for(const x of active) request([base],x,{numberingSystem:x});
  for(const x of active) {
    request([withNu(x)],x);
    plan.push(["same",x,"Property numberingSystem couldn't be set through locale extension key nu."]);
  }
  for(const x of active) {
    const y=active.findLast(y=>y!==x);
    if(y===undefined) continue;
    request([withNu(y)],x,{numberingSystem:x});
    plan.push(["same",x,"Options value for property numberingSystem doesn't override locale extension key nu."]);
  }
  return plan;
}

export function traceIntlSystemChoice(ctx,script,path) {
  const pre=environment(ctx,path), plan=events(path,pre), undo=[];
  const C=ctx.Intl.NumberFormat;
  const fresh=new Set();
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let cursor=0,checked=0,last,outstanding=false;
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
    hook(ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      const [,tag,bag]=next("make");
      assert.equal(target,ctx.Intl.NumberFormat,path);
      assert.equal(args.length,tag===undefined?0:bag===undefined?1:2,path);
      if(Array.isArray(tag)) {
        allocated(args[0],ctx.Array.prototype);
        assert.deepEqual(Array.from(args[0]),tag,path);
      } else if(tag!==undefined) assert.equal(args[0],tag,path);
      if(bag) {
        allocated(args[1],ctx.Object.prototype);
        assert.deepEqual(Reflect.ownKeys(args[1]),["numberingSystem"],path);
        own(args[1],"numberingSystem",bag.numberingSystem);
      }
      last=Reflect.construct(fn,args,target);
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
    assert.equal(script.runInContext(ctx,{timeout:2500}),undefined,path);
    assert.equal(cursor,plan.length,path);
    assert.equal(outstanding,false,path);
    assert.equal(checked,pre.count,path);
    return checked;
  } finally {
    for(const restore of undo) restore();
  }
}
