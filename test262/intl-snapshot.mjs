import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/ListFormat/prototype/resolvedOptions/caching.js",{
    service:"ListFormat", properties:false, sha256:"095844782432fac610f7e56520803d2e1f2ba35160e7976f173d9ddac895516c",
  }],
  ["test/intl402/ListFormat/prototype/resolvedOptions/type.js",{
    service:"ListFormat", properties:true, sha256:"659429abff2ae5c65bef86ccac142833729945efe63e88090ed063aa73b8ca6b",
  }],
  ["test/intl402/RelativeTimeFormat/prototype/resolvedOptions/caching.js",{
    service:"RelativeTimeFormat", properties:false, sha256:"d97985afb29d6c8cb978f84c0264f8698834205e922af8459a8e3196b51407ca",
  }],
  ["test/intl402/RelativeTimeFormat/prototype/resolvedOptions/type.js",{
    service:"RelativeTimeFormat", properties:true, sha256:"f55fe30bc56705cfdf5f16704417bc2ea61a74e9c43869080e81bd8ced84ae7b",
  }],
  ["test/intl402/Segmenter/prototype/resolvedOptions/caching.js",{
    service:"Segmenter", properties:false, sha256:"fb29e8b7fbf3fadd10c1bdb748259311d05233afba1674c828093809b8161057",
  }],
  ["test/intl402/Segmenter/prototype/resolvedOptions/type-without-lbs.js",{
    service:"Segmenter", properties:true, sha256:"7b830b77cc17db556903f2a5344c525f8142b942aefb883830af360222df7b41",
  }],
]);

const propertiesByService={
  ListFormat:["locale","type","style"],
  RelativeTimeFormat:["locale","style","numeric","numberingSystem"],
  Segmenter:["locale","granularity"]
};
const payload={
  ListFormat:{input:{style:"short",type:"unit"}, values:{type:"unit",style:"short"}},
  RelativeTimeFormat:{input:{style:"short",numeric:"auto"}, values:{style:"short",numeric:"auto"}},
  Segmenter:{input:{lineBreakStyle:"loose",granularity:"word"},
    values:{granularity:"word",lineBreakStyle:undefined}}
};

function plan(path) {
  const p=files.get(path);
  assert.ok(p,path);
  return p;
}

export const intlSnapshotSite = path => files.has(path);

export function intlSnapshotMetadata(row,profile) {
  const {path}=row,p=plan(path);
  const includes=p.properties?["propertyHelper.js"]:[];
  assert.equal(profile,p.properties?"intlSnapshotProperty":"intlSnapshot",path);
  assert.equal(row.sha256,p.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl."+p.service],includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

export function preflightIntlSnapshot(ctx,path) {
  const {service,properties}=plan(path);
  const ctor=ctx.Intl[service];
  assert.equal(typeof ctor,"function",path);
  if(properties) assert.equal(new ctor("en-us").resolvedOptions().locale,"en-US",path);
  return properties?1:2;
}

// The caller runs the unmodified script first. In this separate realm
// the target remains the real instance, its native result object is
// retained, and only the helper sees a transparent write/delete probe.
export function traceIntlSnapshot(ctx,script,path) {
  const {service,properties}=plan(path);
  const {input,values}=payload[service], want=Object.entries({locale:"en-US",...values});
  const unpatch=[], objects=[], saved=[];
  let instance,probes=0;
  function trace(target,k,hooks) {
    const d=Object.getOwnPropertyDescriptor(target,k);
    Object.defineProperty(target,k,{...d,value:new Proxy(d.value,hooks)});
    unpatch.unshift(()=>Object.defineProperty(target,k,d));
  }
  try {
    trace(ctx.Intl,service,{
      construct(fn,args,target) {
        assert.equal(instance,undefined,path);
        assert.equal(args.length,properties?2:1,path);
        assert.equal(args[0],"en-us",path);
        if(properties) {
          assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(args[1]),Object.keys(input),path);
          for (const [k,v] of Object.entries(input))
            assert.equal(Object.getOwnPropertyDescriptor(args[1],k).value,v,path);
        }
        instance=Reflect.construct(fn,args,target);
        assert.equal(Object.getPrototypeOf(instance),fn.prototype,path);
        return instance;
      }
    });
    trace(ctx.Intl[service].prototype,"resolvedOptions",{
      apply(fn,self,args) {
        assert.ok(self && self===instance,path);
        assert.equal(args.length,0,path);
        const r=Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(r),ctx.Object.prototype,path);
        assert.ok(!objects.includes(r),path);
        assert.deepEqual(Reflect.ownKeys(r),propertiesByService[service],path);
        objects.push(r);
        saved.push(Object.getOwnPropertyDescriptors(r));
        return r;
      }
    });
    if(properties) trace(ctx,"verifyProperty",{
      apply(fn,self,args) {
        const [o,k,desc]=args;
        assert.equal(args.length,3,path);
        assert.equal(objects.length,1,path);
        assert.equal(o,objects[0],path);
        const [name,value]=want[probes++];
        assert.equal(k,name,path);
        const expected=value===undefined?undefined:
          {value,writable:true,enumerable:true,configurable:true};
        assert.deepEqual(Object.getOwnPropertyDescriptor(o,k),expected,path);
        if(expected) {
          assert.equal(Object.getPrototypeOf(desc),ctx.Object.prototype,path);
          assert.deepEqual({...desc},expected,path);
        } else assert.equal(desc,undefined,path);
        const effects=[];
        const observer=new Proxy(o,{
          set(t,key,v) {
            effects.push(["write",key,v]);
            return Reflect.set(t,key,v,t);
          },
          deleteProperty(t,key) {
            effects.push(["delete",key]);
            return Reflect.deleteProperty(t,key);
          }
        });
        const ok=Reflect.apply(fn,self,[observer,k,desc]);
        assert.equal(ok,true,path);
        assert.deepEqual(effects,expected?[
          ["write",k,"unlikelyValue"],["write",k,value],["delete",k]
        ]:[],path);
        assert.equal(Object.getOwnPropertyDescriptor(o,k),undefined,path);
        return ok;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:1800}),properties?true:undefined,path);
    assert.equal(objects.length,properties?1:2,path);
    assert.equal(probes,properties?3:0,path);
    if(!properties) {
      assert.deepEqual(Object.getOwnPropertyDescriptors(objects[0]),saved[0],path);
      assert.deepEqual(saved[1],saved[0],path);
    }
    return objects.length;
  } finally {
    for(const f of unpatch) f();
  }
}
