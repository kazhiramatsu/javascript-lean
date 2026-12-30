import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/Intl/supportedValuesOf/calendars.js",{
    key:"calendar", helper:false,
    features:["Intl-enumeration","Intl.Locale","Array.prototype.includes"], sha256:"f80a61a232d4ab01b3127894c06976a7d5bf679371d51abd3b3449f85c03ecf0",
  }],
  ["test/intl402/Intl/supportedValuesOf/collations.js",{
    key:"collation", helper:false,
    features:["Intl-enumeration","Intl.Locale","Array.prototype.includes"], sha256:"4169d91c00848e9ca5ab4af7651358d0d1feb186d952b5c127f4faeb6fbd29cc",
  }],
  ["test/intl402/Intl/supportedValuesOf/currencies.js",{
    key:"currency", helper:false,
    features:["Intl-enumeration"], sha256:"3c14577fc7b222885a4c7760dff41dbcb73001225918ddfc37b07faf9d8543a3",
  }],
  ["test/intl402/Intl/supportedValuesOf/numberingSystems.js",{
    key:"numberingSystem", helper:false,
    features:["Intl-enumeration","Intl.Locale"], sha256:"191e621244fb63ebc6cb3228bf3b68e4643f45d9bc9b5f8d032ec522b15f4e9a",
  }],
  ["test/intl402/Intl/supportedValuesOf/timeZones.js",{
    key:"timeZone", helper:true,
    features:["Intl-enumeration"], sha256:"b2e964be58db0bbc615adb924731373ec753d360de4c4461ee79be0bd563adbd",
  }],
  ["test/intl402/Intl/supportedValuesOf/units.js",{
    key:"unit", helper:true,
    features:["Intl-enumeration","Array.prototype.includes"], sha256:"3dcc97a3883f5fce285ed5877655bbf8c4478eaf662d4b294f81da961533e518",
  }],
]);

// Canonical keys of ECMA-402 (2026) Tables 2 and 30. No data are
// obtained from the implementation under test.
const units="acre bit byte celsius centimeter day degree fahrenheit fluid-ounce foot gallon gigabit gigabyte gram hectare hour inch kilobit kilobyte kilogram kilometer liter megabit megabyte meter microsecond mile mile-scandinavian milliliter millimeter millisecond minute month nanosecond ounce percent petabyte pound second stone terabit terabyte week yard year".split(" ");
const digits="adlm ahom arab arabext bali beng bhks brah cakm cham deva diak fullwide gara gong gonm gujr gukh guru hanidec hmng hmnp java kali kawi khmr knda krai lana lanatham laoo latn lepc limb mathbold mathdbl mathmono mathsanb mathsans mlym modi mong mroo mtei mymr mymrepka mymrpao mymrshan mymrtlng nagm newa nkoo olck onao orya osma outlined rohg saur segment shrd sind sinh sora sund sunu takr talu tamldec telu thai tibt tirh tnsa tols vaii wara wcho".split(" ");
const typeRE=/^[a-z0-9]{3,8}(-[a-z0-9]{3,8})*$/;

function at(path) {
  const p=files.get(path);
  assert.ok(p,path);
  return p;
}

export const catalogShapeNumbers = path => files.get(path)?.key === "numberingSystem";
export const catalogShapeSite = path => files.has(path);

export function catalogShapeMetadata(row,profile) {
  const {path}=row,p=at(path);
  const includes=p.helper?["compareArray.js","testIntl.js"]:["compareArray.js"];
  assert.equal(profile,p.helper?"intlCatalogShapeHelper":"intlCatalogShape",path);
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


function admitted(ctx,key,snapshot,path) {
  const xs=checkList(ctx,key,snapshot,path);
  if (key==="calendar") assert.ok(xs.includes("gregory"),path);
  if (key==="collation") assert.ok(!xs.includes("search") && !xs.includes("standard"),path);
  if (key==="timeZone") for (const z of xs) {
    assert.ok(z!=="Etc/UTC" && z!=="Etc/GMT",path+": "+z);
    assert.ok(/^Etc\/GMT[+-][0-9]{1,2}$/.test(z) ||
      z.split("/").every(s=>/^[A-Za-z_][A-Za-z._-]{0,13}$/.test(s)),path+": "+z);
  }
  if (["calendar","collation","numberingSystem"].includes(key)) for (const x of xs) {
    assert.notEqual(x,"true",path);
    assert.equal(new ctx.Intl.Locale("und",{[key]:x})[key],x,path+": "+x);
  }
  return xs;
}

export function preflightIntlCatalogShape(ctx,path) {
  const {key}=at(path);
  return admitted(ctx,key,ctx.Intl.supportedValuesOf(key),path).length;
}

// A separate fresh realm with the pinned harness installed. A snapshot
// supplies the advertised data, not the source-selected operations.
export function traceIntlCatalogShape(ctx,script,path) {
  const {key}=at(path);
  const probe=ctx.Intl.supportedValuesOf(key);
  const xs=admitted(ctx,key,probe,path);
  const typed=["calendar","collation","numberingSystem"].includes(key);
  const undo=[];
  const calls=[], found=[], checks=[];
  let first,second,sorted,set,helper;
  function patch(object,field,hooks) {
    const prop=Object.getOwnPropertyDescriptor(object,field);
    assert.equal(typeof prop.value,"function",path);
    Object.defineProperty(object,field,{...prop,value:new Proxy(prop.value,hooks)});
    undo.unshift(()=>Object.defineProperty(object,field,prop));
  }
  try {
    patch(ctx.Intl,"supportedValuesOf",{
      apply(fn,self,args) {
        assert.equal(self,ctx.Intl,path);
        assert.deepEqual(Array.from(args),[key],path);
        const r=Reflect.apply(fn,self,args);
        assert.notEqual(r,probe,path);
        assert.notEqual(r,first,path);
        assert.equal(Object.getPrototypeOf(r),ctx.Array.prototype,path);
        assert.ok(Array.isArray(r) && !second,path);
        assert.deepEqual(Array.from(r),xs,path);
        if (!first) first=r;
        else second=r;
        return r;
      }
    });
    patch(ctx.Array.prototype,"sort",{
      apply(fn,self,args) {
        if (self!==second) return Reflect.apply(fn,self,args);
        assert.ok(second && !sorted,path);
        assert.equal(args.length,0,path);
        sorted=Reflect.apply(fn,self,args);
        assert.equal(sorted,second,path);
        assert.deepEqual(Array.from(sorted),xs,path);
        return sorted;
      }
    });
    patch(ctx,"Set",{
      construct(fn,args,target) {
        const s=Reflect.construct(fn,args,target);
        if (first && args[0]===first) {
          assert.ok(sorted && !set,path);
          assert.equal(args.length,1,path);
          set=s;
          assert.equal(s.size,xs.length,path);
          assert.deepEqual(Array.from(s),xs,path);
        }
        return s;
      }
    });
    if (typed || key==="currency") {
      const expect=typed?typeRE:/^[A-Z]{3}$/;
      patch(ctx.RegExp.prototype,"test",{
        apply(fn,self,args) {
          const b=Reflect.apply(fn,self,args);
          if (self.source===expect.source && self.flags==="") {
            assert.ok(set && b,path);
            assert.deepEqual(Array.from(args),[xs[checks.length]],path);
            checks.push(args[0]);
          }
          return b;
        }
      });
    }
    if (typed) patch(ctx.Intl,"Locale",{
      construct(fn,args,target) {
        assert.equal(checks.length,xs.length,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],"und",path);
        assert.deepEqual(Reflect.ownKeys(args[1]),[key],path);
        const x=Object.getOwnPropertyDescriptor(args[1],key).value;
        assert.equal(x,xs[calls.length],path);
        const r=Reflect.construct(fn,args,target);
        assert.equal(r[key],x,path);
        calls.push(x);
        return r;
      }
    });
    if (key==="timeZone") patch(ctx,"isCanonicalizedStructurallyValidTimeZoneName",{
      apply(fn,self,args) {
        assert.ok(set,path);
        assert.deepEqual(Array.from(args),[xs[checks.length]],path);
        const r=Reflect.apply(fn,self,args);
        assert.equal(r,true,path);
        checks.push(args[0]);
        return r;
      }
    });
    if (key==="unit") patch(ctx,"allSimpleSanctionedUnits",{
      apply(fn,self,args) {
        assert.ok(set && !helper,path);
        assert.equal(args.length,0,path);
        helper=Reflect.apply(fn,self,args);
        assert.deepEqual(Array.from(helper).sort(),units,path);
        return helper;
      }
    });
    patch(ctx.Array.prototype,"includes",{
      apply(fn,self,args) {
        const b=Reflect.apply(fn,self,args);
        if (helper && self===helper) {
          assert.deepEqual(Array.from(args),[xs[checks.length]],path);
          assert.ok(b && !args[0].includes("-per-"),path);
          checks.push(args[0]);
        } else if (first && self===first) {
          assert.equal(args.length,1,path);
          found.push([args[0],b]);
        }
        return b;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:2900}),undefined,path);
    assert.ok(first && second && sorted && set,path);
    assert.deepEqual(Array.from(first),xs,path);
    assert.deepEqual(Array.from(second),xs,path);
    assert.deepEqual(checks,xs,path);
    assert.deepEqual(calls,typed?xs:[],path);
    assert.deepEqual(found,key==="calendar"?[["gregory",true]]:
      key==="collation"?[["standard",false],["search",false]]:[],path);
    return {advertised:xs.length,checked:checks.length,localized:calls.length};
  } finally {
    for (const f of undo) f();
  }
}
