import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/Collator/missing-unicode-ext-value-defaults-to-true.js","6710a3d66f74310b3d13cd27c130a6c1a9fc48ae028dfb91c7a42f3d13364e1d"],
  ["test/intl402/Collator/numeric-and-caseFirst.js","17e5dd5bcc365cb9715784950ebb7cc580090304ea93a85610a4a2b7bc5e06c4"]
]);
const options=path=>path.endsWith("/numeric-and-caseFirst.js");
export const intlCollatorRequestedSite=path=>paths.has(path);
export function intlCollatorRequestedProfile(path) {
  if (paths.has(path)) return options(path)?"intlCollatorRequestedOptions":"intlCollatorRequested";
}
export function intlCollatorRequestedMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlCollatorRequestedProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  const files=options(path)?["testIntl.js"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],files,["assert.js","sta.js",...files],["sloppy","strict"]],path);
}

const axes=[
  ["numeric","kn",[true,false]],
  ["caseFirst","kf",["upper","lower","false"]]
];
const suffixes=["-u-co-phonebk-kn","-u-kn-co-phonebk","-u-co-phonebk-kn-true","-u-kn-true-co-phonebk"];

function environment(ctx,path) {
  assert.ok(paths.has(path),path);
  const C=ctx.Intl.Collator;
  const base=new C().resolvedOptions().locale;
  assert.ok(["en","en-US","en-GB","de","de-DE"].includes(base),path+" default "+base);
  const probe=(tag,bag)=>new C([tag],bag).resolvedOptions();
  assert.equal(probe(base).locale,base,path);
  if (options(path)) {
    for (const [key,k,vs] of axes) for (const v of vs) {
      const single=probe(base+"-u-"+k+"-"+v);
      assert.equal(single[key],v,path);
      assert.equal(probe(base,{[key]:v})[key],v,path);
      assert.equal(single.locale,base+"-u-"+k+(v===true?"":"-"+v),path);
    }
    return {base,count:10};
  }
  const phone=probe(base+"-u-co-phonebk");
  assert.ok(["default","phonebk"].includes(phone.collation),path);
  const retained=phone.collation==="phonebk"?"-u-co-phonebk":"";
  assert.equal(phone.locale,base+retained,path);
  const numeric=probe(base+"-u-kn");
  assert.equal(numeric.numeric,true,path);
  assert.equal(numeric.locale,base+"-u-kn",path);
  return {base,count:16,locale:base+(retained||"-u")+"-kn"};
}
export const preflightIntlCollatorRequested=(ctx,path)=>environment(ctx,path).count;

function events(path,{base,locale}) {
  const plan=[];
  function start() {
    plan.push(["make"],["read",{locale:base}]);
  }
  if (options(path)) {
    for (const [key,k,vs] of axes) {
      start();
      plan.push(["base",base]);
      const request=(x,tag,bag)=>plan.push(["make",tag,bag],["read",{[key]:x}]);
      for (const x of vs) request(x,base,{[key]:x});
      for (const x of vs) {
        request(x,base+"-u-"+k+"-"+x);
        plan.push(["same",x,x]);
      }
      for (const x of vs) {
        const other=vs.findLast(y=>y!==x);
        request(x,base+"-u-"+k+"-"+other,{[key]:x});
        plan.push(["same",x,x]);
      }
    }
  } else {
    for (const suffix of suffixes) {
      start();
      const fields={locale,numeric:true};
      plan.push(["make",base+suffix,{usage:"sort"}],["read",fields],["read",fields],
        ["same",true,true],["same",-1,-1],["same",-1,-1],["same",true,true]);
    }
  }
  return plan;
}

export function traceIntlCollatorRequested(ctx,script,path) {
  const pre=environment(ctx,path), plan=events(path,pre), undo=[];
  const C=ctx.Intl.Collator;
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const made=new Set(), records=new Set(), bags=new Set();
  let cursor=0, checked=0, last;
  function next(name) {
    const item=plan[cursor++];
    assert.equal(item?.[0],name,path+" at "+cursor);
    return item;
  }
  function data(o,k,v) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),
      {value:v,writable:true,enumerable:true,configurable:true},path+" "+k);
  }
  try {
    hook(ctx.Intl,"Collator",{construct(fn,args) {
      const [,tag,bag]=next("make");
      assert.equal(args.length,tag===undefined?0:bag===undefined?1:2,path);
      if (tag!==undefined) {
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(args[0]),[tag],path);
      }
      if (bag!==undefined) {
        assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
        assert.ok(!bags.has(args[1]),path);
        bags.add(args[1]);
        assert.deepEqual(Reflect.ownKeys(args[1]),Object.keys(bag),path);
        for (const [k,v] of Object.entries(bag)) data(args[1],k,v);
      }
      last=Reflect.construct(fn,args);
      assert.ok(!made.has(last),path);
      made.add(last);
      return last;
    }});
    hook(C.prototype,"resolvedOptions",{apply(fn,self,args) {
      const [,fields]=next("read");
      assert.equal(self,last,path);
      assert.equal(args.length,0,path);
      const record=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(record),ctx.Object.prototype,path);
      assert.ok(!records.has(record),path);
      records.add(record);
      for (const [k,v] of Object.entries(fields)) data(record,k,v);
      return record;
    }});
    if (options(path)) hook(ctx,"getLocaleBaseName",{apply(fn,self,args) {
      const [,base]=next("base");
      assert.deepEqual(Array.from(args),[base],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,base,path);
      return result;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      const [,x,y]=next("same");
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],x,path);
      assert.equal(args[1],y,path);
      assert.equal(typeof args[2],"string",path);
      const result=Reflect.apply(fn,self,args);
      checked++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(cursor,plan.length,path);
    assert.equal(made.size,options(path)?17:8,path);
    assert.equal(records.size,options(path)?17:12,path);
    assert.equal(checked,pre.count,path);
    return checked;
  } finally {
    for (const restore of undo) restore();
  }
}
