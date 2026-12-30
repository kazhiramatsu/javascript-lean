import assert from "node:assert/strict";

const paths=new Map([
  ["test/intl402/Intl/supportedValuesOf/calendars-accepted-by-DisplayNames.js",{
    key:"calendar", profile:"intlCatalogDisplayHelper",
    includes:["testIntl.js"], features:["Intl-enumeration","Intl.DisplayNames-v2","Array.prototype.includes"],
    sha256:"f8c4822e7b4391ace79d893fecb94f785772f6835a7a0ff1951dd1c33e8621b4",
  }],
  ["test/intl402/Intl/supportedValuesOf/collations-accepted-by-Collator.js",{
    key:"collation", profile:"intlCatalogDisplayCollation",
    includes:["testIntl.js"], features:["Intl-enumeration","Array.prototype.includes"],
    sha256:"3dfd22c9ec8687820954307961efdf242a6ad9c29c2bca8ee8814ed8109c55e1",
  }],
  ["test/intl402/Intl/supportedValuesOf/currencies-accepted-by-DisplayNames.js",{
    key:"currency", profile:"intlCatalogDisplay",
    includes:[], features:["Intl-enumeration","Intl.DisplayNames","Array.prototype.includes"],
    sha256:"245daa12b1f421b5aafea721375297eb052dea2d84ebe1ce1d3c55d8f106046f",
  }],
  ["test/intl402/Intl/supportedValuesOf/timeZones-include-non-continental.js",{
    key:"timeZone", profile:"intlCatalogDisplayZone",
    includes:[], features:["Intl-enumeration"],
    sha256:"076b7f88f9f86e6fdc0c11684daf0955bd692a87d7e4e476470bf313ee282f31",
  }],
]);

export const catalogZoneDifference = path => paths.get(path)?.key === "timeZone";
export const catalogDisplaySite = path => paths.get(path)?.key === "calendar";
export const serviceDifference = path => ["currency","collation"].includes(paths.get(path)?.key);
export const serviceProfile = profile => profile==="intlCatalogDisplay" || profile==="intlCatalogDisplayCollation";

export function serviceMessage(path) {
  assert.ok(serviceDifference(path),path);
  return plan(path).key==="currency"
    ? "ADP supported but not returned by supportedValuesOf"
    : "pinyin is supported by Collator";
}

function expectFirst(ctx,script,path) {
  const proto=ctx.Test262Error.prototype;
  assert.throws(()=>script.runInContext(ctx,{timeout:4100}),
    e=>Object.getPrototypeOf(e)===proto && e.message===serviceMessage(path),path);
}

// Observe the original Script before installing any probes. The replay
// requires the complete prefix through the failing membership or locale
// search and the very same exception in a second realm.
export function observeCatalogDifference(row,profile,script,fresh) {
  catalogDisplayMetadata(row,profile);
  assert.ok(serviceDifference(row.path),row.path);
  expectFirst(fresh(),script,row.path);
  const traced=traceIntlCatalogDisplay(fresh(),script,row.path);
  assert.equal(traced.failure,serviceMessage(row.path),row.path);
  return 1;
}

function plan(path) {
  const p=paths.get(path);
  assert.ok(p,path);
  return p;
}

export function catalogDisplayMetadata(row,profile) {
  const {path}=row,p=plan(path);
  assert.equal(profile,p.profile,path);
  assert.equal(row.sha256,p.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],p.features,p.includes,["assert.js","sta.js",...p.includes],["sloppy","strict"]],path);
}

const locales=["en","ar","de","es","hi","ko","ln","si","sv","zh"];
const typeRE=/^[a-z0-9]{3,8}(-[a-z0-9]{3,8})*$/;

export function inventory(ctx,path,actual) {
  const {key}=plan(path);
  assert.ok(Array.isArray(actual) && actual.length>0,path);
  assert.equal(Object.getPrototypeOf(actual),ctx.Array.prototype,path);
  const list=Array.from(actual);
  assert.equal(new Set(list).size,list.length,path);
  assert.deepEqual(list,list.slice().sort(),path);
  for(const x of list) {
    assert.equal(typeof x,"string",path);
    if(key==="timeZone") assert.ok(x.length>0,path);
    else if(key==="currency") assert.match(x,/^[A-Z]{3}$/,path);
    else assert.match(x,typeRE,path);
    if(key==="collation") assert.ok(!["standard","search","default"].includes(x),path);
  }
  return list;
}

export function preflightIntlCatalogDisplay(ctx,path) {
  const {key}=plan(path);
  assert.equal(key,"calendar",path);
  return inventory(ctx,path,ctx.Intl.supportedValuesOf(key)).length;
}

// Three services use distinct data interfaces. Display names have
// no fallback so undefined means no field. Collation support is
// existential in the locale roster, in source order, with a break.
export function traceIntlCatalogDisplay(ctx,script,path) {
  const {key}=plan(path);
  assert.notEqual(key,"timeZone",path);
  const collation=key==="collation", grid=key==="currency";
  const reference=ctx.Intl.supportedValuesOf(key);
  const xs=inventory(ctx,path,reference), domain=new Set(xs);
  const entries=[], coverage=new Map(), switches=[];
  const undo=[], instances=new Set(), records=new Set();
  let failure,list,receiver,sample=0,check,cursor=0,probe=0,constructed=false;
  let rounds=0,locale=0,visits=0,includes=0;
  function patch(object,field,hooks) {
    const d=Object.getOwnPropertyDescriptor(object,field);
    assert.equal(typeof d.value,"function",path);
    Object.defineProperty(object,field,{...d,value:new Proxy(d.value,hooks)});
    undo.unshift(()=>Object.defineProperty(object,field,d));
  }
  function finish(x,found) {
    assert.equal(typeof found,"boolean",path);
    const second=cursor>=xs.length;
    assert.ok(!failure,path);
    const gap=grid && second && x==="ADP";
    if(!second && collation && x==="pinyin") {
      assert.equal(found,false,path);
      failure=serviceMessage(path);
    } else if(!second) assert.ok(found,path+": missing "+x);
    if(second && (grid || collation || !found)) {
      if(gap) {
        assert.equal(found,true,path);
        assert.equal(domain.has(x),false,path);
      } else assert.equal(domain.has(x),found,path+": "+x);
      check={x,found:gap?false:found,gap};
    }
    if(coverage.has(x)) assert.equal(coverage.get(x),found,path+": inconsistent "+x);
    coverage.set(x,found);
    visits++;
    cursor++;
  }
  try {
    patch(ctx.Intl,"supportedValuesOf",{
      apply(fn,self,args) {
        assert.ok(!list && self===ctx.Intl,path);
        assert.deepEqual(Array.from(args),[key],path);
        list=Reflect.apply(fn,self,args);
        assert.notEqual(list,reference,path);
        assert.deepEqual(inventory(ctx,path,list),xs,path);
        entries.push(...xs);
        return list;
      }
    });
    patch(ctx.Array.prototype,"includes",{
      apply(fn,self,args) {
        const r=Reflect.apply(fn,self,args);
        if(!list || list!==self) return r;
        assert.ok(check,path);
        assert.deepEqual(Array.from(args),[check.x],path);
        assert.equal(r,check.found,path+": "+check.x);
        if(check.gap) failure=serviceMessage(path);
        check=undefined;
        includes++;
        return r;
      }
    });
    if(!grid) patch(ctx,collation?"allCollations":"allCalendars",{
      apply(fn,self,args) {
        assert.ok(list && !sample && !check && cursor===xs.length,path);
        assert.equal(args.length,0,path);
        const helper=Reflect.apply(fn,self,args);
        assert.ok(Array.isArray(helper) && Object.getPrototypeOf(helper)===ctx.Array.prototype,path);
        sample=helper.length;
        assert.equal(sample,collation?19:18,path);
        assert.equal(new Set(helper).size,sample,path);
        for(const x of helper) {
          assert.match(x,typeRE,path);
          assert.notEqual(x,"default",path);
          entries.push(x);
        }
        return helper;
      }
    });
    if(grid) patch(ctx.String,"fromCharCode",{
      apply(fn,self,args) {
        assert.equal(self,ctx.String,path);
        assert.ok(!check && cursor===xs.length+probe && probe<17576,path);
        const i=65+Math.floor(probe/676), j=65+Math.floor(probe/26)%26, k=65+probe%26;
        assert.ok(args.length===3 && args[0]===i && args[1]===j && args[2]===k,path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,String.fromCharCode(i,j,k),path);
        entries.push(result);
        probe++;
        return result;
      }
    });
    if(!collation) {
      patch(ctx.Intl,"DisplayNames",{
        construct(fn,args,target) {
          assert.ok(list && !constructed && args.length===2,path);
          assert.equal(args[0],"en",path);
          assert.deepEqual(Reflect.ownKeys(args[1]),["type","fallback"],path);
          assert.equal(args[1].type,key,path);
          assert.equal(args[1].fallback,"none",path);
          receiver=Reflect.construct(fn,args,target);
          const r=receiver.resolvedOptions();
          assert.equal(r.fallback,"none",path);
          assert.equal(r.type,key,path);
          assert.equal(r.locale,"en",path);
          constructed=true;
          rounds++;
          return receiver;
        }
      });
      patch(ctx.Intl.DisplayNames.prototype,"of",{
        apply(fn,self,args) {
          assert.ok(constructed && !check && self===receiver && cursor<entries.length,path);
          assert.equal(args.length,1,path);
          const x=entries[cursor];
          assert.equal(args[0],x,path);
          const r=Reflect.apply(fn,self,args);
          assert.ok(r===undefined || typeof r==="string",path);
          finish(x,typeof r==="string");
          return r;
        }
      });
    } else {
      patch(ctx.Intl,"Collator",{
        construct(fn,args,target) {
          assert.ok(list && !receiver && !check && cursor<entries.length,path);
          assert.equal(args.length,2,path);
          assert.equal(args[0],locales[locale],path);
          assert.deepEqual(Reflect.ownKeys(args[1]),["collation"],path);
          assert.equal(args[1].collation,entries[cursor],path);
          receiver=Reflect.construct(fn,args,target);
          assert.ok(!instances.has(receiver),path);
          instances.add(receiver);
          rounds++;
          return receiver;
        }
      });
      patch(ctx.Intl.Collator.prototype,"resolvedOptions",{
        apply(fn,self,args) {
          assert.ok(receiver && self===receiver,path);
          assert.equal(args.length,0,path);
          const r=Reflect.apply(fn,self,args);
          assert.ok(!records.has(r),path);
          records.add(r);
          assert.equal(Object.getPrototypeOf(r),ctx.Object.prototype,path);
          assert.equal(r.usage,"sort",path);
          const x=entries[cursor];
          assert.ok(r.collation===x || r.collation==="default",path+": "+x);
          const found=r.collation===x;
          if(x==="standard" || x==="search") assert.ok(!found,path);
          receiver=undefined;
          locale++;
          if(found || locale===locales.length) {
            switches.push(found?locale:-1);
            finish(x,found);
            locale=0;
          }
          return r;
        }
      });
    }
    if(grid || collation) expectFirst(ctx,script,path);
    else assert.equal(script.runInContext(ctx,{timeout:4100}),undefined,path);
    assert.ok(list && !check && locale===0,path);
    assert.deepEqual(Array.from(list),xs,path);
    if(grid || collation) {
      assert.equal(failure,serviceMessage(path),path);
      if(grid) {
        // AAA through ADP, inclusive.
        assert.equal(xs.length,162,path);
        assert.equal(probe,3*26+16,path);
        assert.equal(includes,probe,path);
        assert.equal(cursor,xs.length+probe,path);
        assert.equal(rounds,1,path);
      } else {
        assert.equal(xs.length,12,path);
        assert.equal(xs.indexOf("pinyin"),6,path);
        assert.equal(cursor,7,path);
        assert.equal(sample,0,path);
        assert.equal(includes,0,path);
        assert.equal(switches.length,cursor,path);
        assert.equal(switches.at(-1),-1,path);
        assert.equal(records.size,rounds,path);
        assert.equal(instances.size,rounds,path);
        assert.equal(rounds,switches.slice(0,-1).reduce((a,b)=>a+b,locales.length),path);
        assert.ok(!receiver,path);
      }
      assert.equal(visits,cursor,path);
      return {advertised:xs.length,visits,includes,constructors:rounds,failure};
    }
    const extra=18;
    assert.equal(grid?probe:sample,extra,path);
    assert.equal(cursor,xs.length+extra,path);
    assert.equal(visits,cursor,path);
    assert.equal(rounds,1,path);
    return {advertised:xs.length,extra,visits,includes,constructors:rounds};
  } finally {
    for(const reset of undo) reset();
  }
}
