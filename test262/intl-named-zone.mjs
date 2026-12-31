import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {checkedDateOptions,dateOptionKeys} from "./intl-date-offset.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/timezone-invalid.js","38c1e064c98083b3f4f65b85046849137b5bbb22272f601f7c204a9cbe7aaef4"],
  ["test/intl402/DateTimeFormat/timezone-legacy-non-iana.js","f60559ed86015c8cdb16875d41a43789cb29bf3c263b8af4f9835972a3b882fe"],
  ["test/intl402/DateTimeFormat/timezone-utc.js","b38a6c5ec0863908a8dd053d6a53ea575e93f4c6842b672d00ef4b9547d251c0"],
  ["test/intl402/DateTimeFormat/canonicalize-timezone.js","da7f3f0788d890ef5cb4ab6933292173a27f60e09d019f1e4ddb13178237fc0e"],
  ["test/intl402/DateTimeFormat/canonicalize-utc-timezone.js","ef506ec6b87791db2a6cc14c2ab757473c033e4b0e9c33482fa30a9f6a469f94"]
]);

const cases={
  "timezone-invalid":[
    {key:""},{key:"MEZ"},{key:"Pacific Time"},{key:"cnsha"},{key:"invalid"},
    {key:"Europe/İstanbul"},{key:"asıa/baku"},{key:"europe/brußels"}
  ],
  "timezone-utc":[{key:"UTC",actual:"UTC"},{key:"utc",actual:"UTC"}],
  "timezone-legacy-non-iana":[{key:"ACT",actual:"Australia/Darwin"}],
  "canonicalize-timezone":[
    {key:"Europe/Prague",actual:"Europe/Prague"},
    {key:"Europe/Bratislava",actual:"Europe/Bratislava"},
    {key:"Australia/Canberra",actual:"Australia/Sydney"}
  ],
  "canonicalize-utc-timezone":[{key:"Etc/GMT",actual:"UTC"}]
};

function site(path) {
  assert.ok(files.has(path),path);
  const name=path.split("/").at(-1).slice(0,-3);
  const rows=cases[name],legacy=name==="timezone-legacy-non-iana",alias=name.startsWith("canonicalize-");
  const utc=name==="timezone-utc",invalid=name==="timezone-invalid";
  return {rows,legacy,alias,utc,invalid,profile:legacy?"intlNamedZoneDifference":
    alias?"intlNamedZoneAlias":"intlNamedZone"};
}

export const intlNamedZoneSite=path=>files.has(path);
export function intlNamedZoneMetadata(row,profile) {
  const {path}=row;
  const choice=site(path);
  assert.equal(profile,choice.profile,path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],choice.alias?["canonical-tz"]:[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function message(plan,{key,actual}) {
  if(plan.legacy) return "Time zone: "+key;
  if(plan.invalid) return "Invalid time zone name "+key+" was not rejected.";
  if(plan.utc) return "Time zone name "+key+" was not correctly accepted.";
  const target=key==="Etc/GMT"?"'UTC'":actual;
  return "Time zone name "+key+" should be preserved and not canonicalized to "+target;
}

export function intlNamedZoneMessage(path) {
  const plan=site(path);
  assert.ok(plan.legacy||plan.alias,path);
  const row=plan.rows.at(-1),why=message(plan,row);
  return plan.legacy?why+" Expected a RangeError to be thrown but no exception was thrown at all":
    why+' Expected SameValue(«"'+row.actual+'"», «"'+row.key+'"») to be true';
}

function failure(ctx,script,path,origin) {
  const expected=intlNamedZoneMessage(path);
  assert.throws(()=>script.runInContext(ctx,{timeout:4000}),e=>{
    assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
    assert.equal(e.constructor,ctx.Test262Error,path);
    assert.equal(e.message,expected,path);
    if(origin) assert.equal(e,origin(),path);
    return true;
  },path);
}

// Only the observed prefix is replayed. Nothing after the first failed
// assertion of a Script is attributed to that Script.
function inspect(row,script,ctx) {
  const {path}=row,plan=site(path),{rows,legacy,alias,invalid,utc}=plan;
  intlNamedZoneMetadata(row,plan.profile);
  const DF=ctx.Intl.DateTimeFormat,inspectOptions=DF.prototype.resolvedOptions;
  const throwing=invalid||legacy,stop=legacy||alias;
  const undo=[],seen=new Set(),errors=new Set(),instances=new Set(),results=new Set();
  const hook=(obj,key,h)=>hookNumberUnit(undo,obj,key,h,path);
  let at=0,phase=throwing?"throws":"create",owner,origin,expected;
  function transition(from,to) {
    assert.equal(phase,from,path);
    phase=to;
  }
  function assertResult(fn,self,args,prior) {
    try {
      const out=Reflect.apply(fn,self,args);
      transition(prior,throwing?"throws":"create");
      at++;
      return out;
    } catch(e) {
      assert.ok(stop,path);
      assert.equal(at,rows.length-1,path);
      transition(prior,"failure");
      origin=e;
      throw e;
    }
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      transition("create","init");
      const item=rows[at];
      assert.ok(item,path);
      assert.equal(args.length,2,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      if(legacy) assert.equal(args[0],undefined,path);
      else {
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(args[0]),alias?[]:["de-de"],path);
      }
      assert.ok(!seen.has(args[1]),path);
      seen.add(args[1]);
      const bag=checkedDateOptions(ctx,path,args[1],{timeZone:item.key});
      try {owner=Reflect.construct(fn,[args[0],bag.proxy],target);}
      catch(e) {
        assert.ok(invalid,path);
        bag.at(6);
        assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
        assert.equal(e.constructor,ctx.RangeError,path);
        assert.equal(e.message,"Invalid time zone specified: "+item.key,path);
        assert.ok(!errors.has(e),path);
        errors.add(e);
        transition("init","abrupt");
        throw e;
      }
      assert.ok(!invalid,path);
      bag.at(dateOptionKeys.length);
      assert.equal(Object.getPrototypeOf(owner),DF.prototype,path);
      assert.ok(!instances.has(owner),path);
      instances.add(owner);
      if(legacy) {
        // Auxiliary probe only. The original thunk does not read options.
        const probe=Reflect.apply(inspectOptions,owner,[]);
        assert.equal(probe.timeZone,item.actual,path);
        transition("init","returned");
      } else transition("init","options");
      return owner;
    }});
    hook(DF.prototype,"resolvedOptions",{apply(fn,self,args) {
      transition("options","read");
      assert.equal(self,owner,path);
      assert.equal(args.length,0,path);
      const result=Reflect.apply(fn,self,args),item=rows[at];
      assert.ok(!results.has(result),path);
      results.add(result);
      assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(result,"timeZone"),
        {value:item.actual,enumerable:true,configurable:true,writable:true},path);
      expected=item.key;
      return new Proxy(result,{get(t,k,r){
        assert.equal(k,"timeZone",path);
        transition("read",utc?"upper":"same");
        return Reflect.get(t,k,r);
      }});
    }});
    if(utc) hook(ctx.String.prototype,"toUpperCase",{apply(fn,self,args) {
      transition("upper","same");
      assert.equal(self,rows[at].key,path);
      assert.equal(args.length,0,path);
      expected=Reflect.apply(fn,self,args);
      assert.equal(expected,"UTC",path);
      return expected;
    }});
    if(!throwing) hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      transition("same","assert");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[rows[at].actual,expected,message(plan,rows[at])],path);
      return assertResult(fn,self,args,"assert");
    }});
    if(throwing) hook(ctx.assert,"throws",{apply(fn,self,args) {
      transition("throws","create");
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(args[2],message(plan,rows[at]),path);
      const thunk=new Proxy(args[1],{apply(cb,r,argv) {
        assert.equal(argv.length,0,path);
        const out=Reflect.apply(cb,r,argv);
        assert.equal(out,undefined,path);
        assert.ok(legacy,path);
        transition("returned","complete");
        return out;
      }});
      return assertResult(fn,self,[args[0],thunk,args[2]],legacy?"complete":"abrupt");
    }});
    if(stop) failure(ctx,script,path,()=>origin);
    else assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    const n=rows.length;
    assert.equal(phase,stop?"failure":throwing?"throws":"create",path);
    assert.deepEqual([at,seen.size,instances.size,errors.size,results.size],
      [stop?n-1:n,n,invalid?0:n,invalid?n:0,throwing?0:n],path);
    return at;
  } finally {
    for(const f of undo) f();
  }
}

export function observeIntlNamedZone(row,script,ctx) {
  assert.equal(site(row.path).profile,"intlNamedZone",row.path);
  return inspect(row,script,ctx);
}

export function observeIntlNamedZoneFailure(row,script,fresh) {
  const plan=site(row.path);
  assert.ok(plan.alias||plan.legacy,row.path);
  intlNamedZoneMetadata(row,plan.profile);
  const first=fresh();
  failure(first,script,row.path);
  const second=fresh();
  assert.notEqual(first,second,row.path);
  assert.equal(inspect(row,script,second),plan.rows.length-1,row.path);
  return 1;
}

export function observeZoneFailure(row,source,harness,observe=observeIntlNamedZoneFailure) {
  let seen=0;
  for(const mode of row.modes) {
    const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:row.path});
    seen+=observe(row,script,()=>{
      const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
      for(const file of row.harness)
        new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
      return ctx;
    });
  }
  assert.equal(seen,row.modes.length,row.path);
  return seen;
}
