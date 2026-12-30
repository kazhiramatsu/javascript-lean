import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/DurationFormat/constructor-options-numberingSystem-valid.js",{
    key:"numberingSystem", service:"DurationFormat", features:["Intl.DurationFormat"],
    sha256:"678b6b59557a096c7f753c979fe6425bff23e6f049c49a38d7246c2a066abbf5", helper:false,
  }],
  ["test/intl402/Intl/supportedValuesOf/calendars-accepted-by-DateTimeFormat.js",{
    key:"calendar", service:"DateTimeFormat", features:["Intl-enumeration","Array.prototype.includes"],
    sha256:"75dc87ea2909cd52e969b085f3030a6006596521b9f9b9f36c78e85865396081", helper:true,
  }],
  ["test/intl402/Intl/supportedValuesOf/currencies-accepted-by-NumberFormat.js",{
    key:"currency", service:"NumberFormat", features:["Intl-enumeration"],
    sha256:"8e2a85521fb72c779bc01ff0fe437f055e4077e3075ee31c0ca249f00811ffa1", helper:false,
  }],
  ["test/intl402/Intl/supportedValuesOf/numberingSystems-accepted-by-DateTimeFormat.js",{
    key:"numberingSystem", service:"DateTimeFormat", features:["Intl-enumeration","Array.prototype.includes"],
    sha256:"4a7148e3940771e5ebfcb606af944eeb78e8ca919ab560bbeceb86779606b98a", helper:true,
  }],
  ["test/intl402/Intl/supportedValuesOf/numberingSystems-accepted-by-NumberFormat.js",{
    key:"numberingSystem", service:"NumberFormat", features:["Intl-enumeration","Array.prototype.includes"],
    sha256:"06c66fdb0a9431808cad9caf839dd1eaea68b065bb46264399780e7b368d9e34", helper:true,
  }],
  ["test/intl402/Intl/supportedValuesOf/numberingSystems-accepted-by-RelativeTimeFormat.js",{
    key:"numberingSystem", service:"RelativeTimeFormat", features:["Intl-enumeration","Intl.RelativeTimeFormat","Array.prototype.includes"],
    sha256:"a8eb61e554687651e6ab8842cdb8296172c2470d2f4b90b72b24c7ea1ddc2376", helper:true,
  }],
  ["test/intl402/Intl/supportedValuesOf/numberingSystems-with-simple-digit-mappings.js",{
    key:"numberingSystem", service:"", features:["Intl-enumeration","Array.prototype.includes"],
    sha256:"4522405e721bfac575a4f4d2c1ff83b5ec3845ef9c32044be95704a830ea0820", helper:true,
  }],
  ["test/intl402/Intl/supportedValuesOf/timeZones-accepted-by-DateTimeFormat.js",{
    key:"timeZone", service:"DateTimeFormat", features:["Intl-enumeration"],
    sha256:"1329d0aa3ea6d7f48beed2a15587223a6b63bb46c5f46cad9b80ab191828f19e", helper:false,
  }],
  ["test/intl402/Intl/supportedValuesOf/units-accepted-by-NumberFormat.js",{
    key:"unit", service:"NumberFormat", features:["Intl-enumeration","Array.prototype.includes"],
    sha256:"9da1d6930469c58fa3e540e1105c3fa65baf082db5d197035dad102edb5a22f2", helper:true,
  }],
]);

// Canonical keys of ECMA-402 (2026) Tables 2 and 30. No data are
// obtained from the implementation under test.
const units="acre bit byte celsius centimeter day degree fahrenheit fluid-ounce foot gallon gigabit gigabyte gram hectare hour inch kilobit kilobyte kilogram kilometer liter megabit megabyte meter microsecond mile mile-scandinavian milliliter millimeter millisecond minute month nanosecond ounce percent petabyte pound second stone terabit terabyte week yard year".split(" ");
const digits="adlm ahom arab arabext bali beng bhks brah cakm cham deva diak fullwide gara gong gonm gujr gukh guru hanidec hmng hmnp java kali kawi khmr knda krai lana lanatham laoo latn lepc limb mathbold mathdbl mathmono mathsanb mathsans mlym modi mong mroo mtei mymr mymrepka mymrpao mymrshan mymrtlng nagm newa nkoo olck onao orya osma outlined rohg saur segment shrd sind sinh sora sund sunu takr talu tamldec telu thai tibt tirh tnsa tols vaii wara wcho".split(" ");
const helpers={
  numberingSystem:["allNumberingSystems",100],
  calendar:["allCalendars",18],
  unit:["allSimpleSanctionedUnits",45]
};
const typeRE=/^[a-z0-9]{3,8}(-[a-z0-9]{3,8})*$/;

function at(path) {
  const p=files.get(path);
  assert.ok(p,path);
  return p;
}

export const catalogEntryNumbers = path => files.get(path)?.key === "numberingSystem";
export const catalogEntrySite = path => files.has(path);

export function catalogEntryMetadata(row,profile) {
  const {path}=row,p=at(path);
  const includes=p.helper?["testIntl.js"]:[];
  assert.equal(profile,p.helper?"intlCatalogEntryHelper":"intlCatalogEntry",path);
  assert.equal(row.sha256,p.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],p.features,includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

function checkList(ctx,key,options,path) {
  assert.equal(Object.getPrototypeOf(options),ctx.Array.prototype,path);
  assert.ok(Array.isArray(options) && options.length>0,path);
  const xs=Array.from(options);
  assert.equal(new Set(xs).size,xs.length,path);
  assert.deepEqual(xs,xs.slice().sort(),path);
  for (const x of xs) {
    assert.equal(typeof x,"string",path);
    if (key==="currency") assert.match(x,/^[A-Z]{3}$/,path);
    else if (key==="timeZone") assert.ok(x.length>0,path);
    else if (key!=="unit") assert.match(x,typeRE,path);
  }
  if (key==="unit") assert.deepEqual(xs,units,path);
  if (key==="numberingSystem") for (const x of digits) assert.ok(xs.includes(x),path+": "+x);
  return xs;
}

export function preflightIntlCatalogEntry(ctx,path) {
  const {key,service}=at(path);
  if (service) assert.equal(typeof ctx.Intl[service],"function",path);
  return checkList(ctx,key,ctx.Intl.supportedValuesOf(key),path).length;
}

// A second fresh realm with all pinned harness files already installed.
// No calls are synthesized in the loop. The observer obtains a separate
// reference roster, then validates every source-selected new/resolution.
export function traceIntlCatalogEntry(ctx,script,path) {
  const {key,service,helper}=at(path), mapping=service==="";
  const reference=ctx.Intl.supportedValuesOf(key);
  const first=checkList(ctx,key,reference,path);
  const second=[];
  const undo=[];
  const seen=new Set();
  const planned=mapping?[]:Array.from(first);
  let list, selected, option, reads=0, checks=0, calls=0, requiresCheck=false;
  function patch(object,field,hooks) {
    const prop=Object.getOwnPropertyDescriptor(object,field);
    assert.equal(typeof prop.value,"function",path);
    Object.defineProperty(object,field,{...prop,value:new Proxy(prop.value,hooks)});
    undo.unshift(()=>Object.defineProperty(object,field,prop));
  }
  function begin(extra,count) {
    assert.ok(list && !selected && second.length===0 && !requiresCheck,path);
    assert.equal(reads,planned.length,path);
    assert.equal(Object.getPrototypeOf(extra),ctx.Array.prototype,path);
    const xs=Array.from(extra);
    assert.equal(xs.length,count,path);
    assert.equal(new Set(xs).size,count,path);
    if (mapping) assert.deepEqual(xs.slice().sort(),digits.slice().sort(),path);
    else if (key==="unit") assert.deepEqual(xs.slice().sort(),units,path);
    else for (const x of xs) assert.match(x,typeRE,path);
    second.push(...xs);
    if (!mapping) planned.push(...xs);
    return extra;
  }
  try {
    patch(ctx.Intl,"supportedValuesOf",{
      apply(fn,self,args) {
        assert.equal(self,ctx.Intl,path);
        assert.equal(list,undefined,path);
        assert.deepEqual(Array.from(args),[key],path);
        list=Reflect.apply(fn,self,args);
        assert.notEqual(list,reference,path);
        assert.deepEqual(checkList(ctx,key,list,path),first,path);
        return list;
      }
    });
    if (helper) {
      if (mapping) patch(ctx.Object,"keys",{
        apply(fn,self,args) {
          const out=Reflect.apply(fn,self,args);
          if (args[0]!==ctx.numberingSystemDigits) return out;
          assert.equal(args.length,1,path);
          return begin(out,digits.length);
        }
      });
      else {
        const [name,count]=helpers[key];
        patch(ctx,name,{
          apply(fn,self,args) {
            assert.equal(args.length,0,path);
            return begin(Reflect.apply(fn,self,args),count);
          }
        });
      }
      patch(ctx.Array.prototype,"includes",{
        apply(fn,self,args) {
          const actual=Reflect.apply(fn,self,args);
          if (!list || self!==list) return actual;
          assert.ok(mapping || requiresCheck,path);
          assert.ok(checks<second.length,path);
          assert.deepEqual(Array.from(args),[second[checks]],path);
          assert.equal(actual,first.includes(second[checks]),path);
          if (mapping) assert.equal(actual,true,path);
          requiresCheck=false;
          checks++;
          return actual;
        }
      });
    }
    if (service) {
      const proto=ctx.Intl[service].prototype;
      patch(ctx.Intl,service,{
        construct(fn,args,target) {
          assert.equal(target,ctx.Intl[service],path);
          assert.ok(list && !selected && !requiresCheck && reads<planned.length,path);
          option=planned[reads];
          const expected={[key]:option};
          if (key==="currency" || key==="unit") expected.style=key;
          assert.equal(args.length,2,path);
          assert.equal(args[0],"en",path);
          assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
          assert.deepEqual({...args[1]},expected,path);
          selected=Reflect.construct(fn,args,fn);
          assert.equal(Object.getPrototypeOf(selected),proto,path);
          assert.ok(!seen.has(selected),path);
          seen.add(selected);
          calls++;
          return selected;
        }
      });
      patch(proto,"resolvedOptions",{
        apply(fn,self,args) {
          assert.ok(selected && selected===self,path);
          assert.equal(args.length,0,path);
          const r=Reflect.apply(fn,self,args);
          assert.equal(Object.getPrototypeOf(r),ctx.Object.prototype,path);
          assert.ok(!seen.has(r),path);
          seen.add(r);
          const actual=Object.getOwnPropertyDescriptor(r,key).value;
          assert.equal(typeof actual,"string",path);
          assert.ok(first.includes(actual),path+": "+actual);
          assert.equal(actual===option,first.includes(option),path+": "+option);
          requiresCheck=reads>=first.length;
          selected=undefined;
          reads++;
          return r;
        }
      });
    }
    assert.equal(script.runInContext(ctx,{timeout:2900}),undefined,path);
    assert.ok(list && !selected && !requiresCheck,path);
    assert.equal(second.length>0,helper,path);
    assert.equal(checks,second.length,path);
    assert.equal(calls,planned.length,path);
    assert.equal(reads,calls,path);
    return {advertised:first.length,constructed:calls,helperChecks:checks};
  } finally {
    for(const reset of undo) reset();
  }
}
