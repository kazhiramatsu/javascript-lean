import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/Locale/constructor-options-calendar-valid.js",{
    key:"ca",kind:"tag",n:18,features:["Intl.Locale"],
    sha256:"e30190ad76b38bdd07d9ce24529ac7b34d6da320e0df07272dd57195e2084517"
  }],
  ["test/intl402/Locale/constructor-options-canonicalized.js",{
    key:"ca",kind:"alias",n:8,features:["Intl.Locale"],
    sha256:"5e978ad0e8df3b258dbec4af646532a712c0a28ac906a245f7c28450211d0613"
  }],
  ["test/intl402/Locale/constructor-options-collation-valid.js",{
    key:"co",kind:"tag",n:18,features:["Intl.Locale"],
    sha256:"e1b6b330d62172e723ac79708bdd013c9559d80f1504e8057a86a74e78b08e4a"
  }],
  ["test/intl402/Locale/constructor-options-numberingsystem-valid.js",{
    key:"nu",kind:"tag",n:18,features:["Intl.Locale"],
    sha256:"d95df8c7fa8189de5f3e51d109130f02845fb7ba7c3c4aa7a132acb716d38862"
  }],
  ["test/intl402/Locale/prototype/calendar/canonicalize-case.js",{
    key:"ca",kind:"upper",n:4,features:["Intl.Locale"],
    sha256:"e5685059d997ed885940cfa796c4a12bf5550b4ae0b07ed83690ddbd3f5aa530"
  }],
  ["test/intl402/Locale/prototype/calendar/canonicalize.js",{
    key:"ca",kind:"both",n:1,features:["Intl.Locale"],
    sha256:"f822a4c333493c03b953eabab70fd3cb65fdd35c2052175041f382c1d630fce1"
  }],
  ["test/intl402/Locale/prototype/collation/canonicalize-case.js",{
    key:"co",kind:"upper",n:4,features:["Intl.Locale"],
    sha256:"233f9d44b67247a4a3767f05047c930459bac87ac20b51c5d64a0eded4ddc653"
  }],
  ["test/intl402/Locale/prototype/getCollations/collation-keyword.js",{
    key:"co",kind:"list",n:10,features:["Intl.Locale","Intl.Locale-info"],
    sha256:"bbd0fd6ca30dabbef8fb1190199a49aeacf485f3c3cc0b2a70296bc088ad334c"
  }],
  ["test/intl402/Locale/prototype/getCollations/preferred-from-unicode-extension-true-empty.js",{
    key:"co",kind:"empty",n:4,features:["Intl.Locale","Intl.Locale-info"],
    sha256:"dd26bbd2cbb1cce619bf4f112f9dcebbe3e7b175e2b20f11f0cb5de092e67c10"
  }],
  ["test/intl402/Locale/prototype/getCollations/preferred-from-unicode-extension.js",{
    key:"co",kind:"table",n:44,features:["Intl.Locale","Intl.Locale-info"],
    sha256:"26989c3785c88ae718d45e96f6d6ce4e039604eb69cdfc6dea1a8bbd1fa8b751"
  }],
  ["test/intl402/Locale/prototype/getNumberingSystems/preferred-from-unicode-extension-true-empty.js",{
    key:"nu",kind:"empty",n:4,features:["Intl.Locale","Intl.Locale-info"],
    sha256:"734ea556d842668bdc78f95e43e8caa8a0e648987fbbda5565d0c6f1f5b83d8e"
  }],
  ["test/intl402/Locale/prototype/getNumberingSystems/preferred-from-unicode-extension.js",{
    key:"nu",kind:"table",n:16,features:["Intl.Locale","Intl.Locale-info"],
    sha256:"8e116108f7a4f83024ef65e86b9455bf0152395a04dec1a9ee3294f1e8cf29b2"
  }],
  ["test/intl402/Locale/prototype/numberingSystem/canonicalize-case.js",{
    key:"nu",kind:"upper",n:4,features:["Intl.Locale"],
    sha256:"ee527ad60b17d092c93a969a873f3511a198d531215483e31e336a3f113f9fea"
  }],
]);
const fields={ca:"calendar",co:"collation",nu:"numberingSystem"};
const methods={co:"getCollations",nu:"getNumberingSystems"};
const aliases=new Map([["islamicc","islamic-civil"],["ethiopic-amete-alem","ethioaa"]]);

export const intlKeywordSite=path=>files.has(path);

function plan(path) {
  const p=files.get(path);
  assert.ok(p,path);
  return p;
}

export function intlKeywordMetadata(row,profile) {
  const {path}=row,p=plan(path);
  assert.equal(profile,"intlKeyword",path);
  assert.equal(row.sha256,p.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],p.features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const withArray=kind=>["table","empty","list"].includes(kind);

export function preflightIntlKeyword(ctx,path) {
  const {key,kind,n}=plan(path),proto=ctx.Intl.Locale.prototype;
  assert.equal(typeof Object.getOwnPropertyDescriptor(proto,fields[key]).get,"function",path);
  if(withArray(kind)) {
    assert.equal(typeof proto[methods[key]],"function",path);
    assert.equal(typeof ctx.assert.compareArray,"function",path);
  }
  return n;
}

function payload(path,key,tag,override) {
  assert.equal(typeof tag,"string",path);
  const [base,u,k,...parts]=tag.toLowerCase().split("-");
  assert.ok(["en","de","zh","und"].includes(base),path);
  let prior;
  if(u!==undefined) {
    assert.equal(u,"u",path);
    assert.equal(k,key,path);
    for(const part of parts) assert.match(part,/^[a-z0-9]{3,8}$/,path);
    prior=parts.join("-");
  }
  if(override!==undefined) assert.match(override,/^[A-Za-z0-9]{3,8}(-[A-Za-z0-9]{3,8})*$/,path);
  const value=override===undefined?prior:override.toLowerCase();
  assert.equal(typeof value,"string",path);
  const canonical=key==="ca"?(aliases.get(value)??value):value;
  const slot=canonical==="true"?"":canonical;
  return {slot,tag:base+"-u-"+key+(slot?"-"+slot:"")};
}

export function traceIntlKeyword(ctx,script,path) {
  const {key,kind,n}=plan(path);
  const C=ctx.Intl.Locale,field=fields[key],getter=Object.getOwnPropertyDescriptor(C.prototype,field).get;
  const stringify=C.prototype.toString,undo=[],instances=new Set(),arrays=new Set();
  let calls=0,checks=0,upper,active;
  const order=kind==="both"?["tag","checkTag","get","checkGet"]:
    kind==="list"?["list","checkList"]:
      withArray(kind)?["list","get","checkGet","checkList"]:
        kind==="tag"?["tag","checkTag"]:["get","checkGet"];
  function advance(op,self) {
    assert.ok(active,path+": outside construction");
    if(self!==undefined) assert.equal(self,active.obj,path);
    assert.equal(order[active.index++],op,path);
  }
  function patch(o,k,hooks,what="value") {
    const d=Object.getOwnPropertyDescriptor(o,k);
    Object.defineProperty(o,k,{...d,[what]:new Proxy(d[what],hooks)});
    undo.unshift(()=>Object.defineProperty(o,k,d));
  }
  try {
    if(kind==="upper") patch(ctx.String.prototype,"toUpperCase",{
      apply(fn,self,args) {
        assert.equal(args.length,0,path);
        assert.equal(upper,undefined,path);
        assert.equal(typeof self,"string",path);
        upper=Reflect.apply(fn,self,args);
        assert.equal(upper,self.toUpperCase(),path);
        return upper;
      }
    });
    patch(ctx.Intl,"Locale",{
      construct(fn,args,target) {
        if(active) assert.equal(active.index,order.length,path);
        const literal=kind==="list"||kind==="alias"?calls%2===1:!withArray(kind);
        assert.equal(args.length,literal?2:1,path);
        assert.equal(target,ctx.Intl.Locale,path);
        const [tag,options]=args,values=[tag];
        let override,read=0;
        if(literal) {
          assert.deepEqual(Reflect.ownKeys(options),[field],path);
          assert.equal(Object.getPrototypeOf(options),ctx.Object.prototype,path);
          override=options[field];
          assert.equal(typeof override,"string",path);
          if(kind==="upper") {
            assert.equal(override,upper,path);
            upper=undefined;
          }
          values.push(new Proxy(options,{
            get(o,k,receiver) {
              if(k===field) read++;
              return Reflect.get(o,k,receiver);
            }
          }));
        }
        const intended=payload(path,key,tag,override);
        const value=Reflect.construct(fn,values,target);
        assert.equal(read,literal?1:0,path);
        assert.equal(Object.getPrototypeOf(value),C.prototype,path);
        assert.ok(!instances.has(value),path);
        instances.add(value);
        active={...intended,obj:value,index:0};
        // Additional reads use the original intrinsics and do not advance
        // the expected source trace.
        assert.equal(Reflect.apply(getter,value,[]),intended.slot,path);
        assert.equal(Reflect.apply(stringify,value,[]),intended.tag,path);
        calls++;
        return value;
      }
    });
    patch(C.prototype,field,{
      apply(fn,self,args) {
        advance("get",self);
        assert.equal(args.length,0,path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,active.slot,path);
        return out;
      }
    },"get");
    patch(C.prototype,"toString",{
      apply(fn,self,args) {
        advance("tag",self);
        assert.equal(args.length,0,path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,active.tag,path);
        return out;
      }
    });
    if(withArray(kind)) {
      patch(C.prototype,methods[key],{
        apply(fn,self,args) {
          advance("list",self);
          assert.equal(args.length,0,path);
          const got=Reflect.apply(fn,self,args);
          assert.equal(Object.getPrototypeOf(got),ctx.Array.prototype,path);
          assert.ok(Array.isArray(got) && !arrays.has(got),path);
          assert.deepEqual(Array.from(got),[active.slot],path);
          assert.deepEqual(Object.getOwnPropertyDescriptor(got,0),
            {value:active.slot,writable:true,enumerable:true,configurable:true},path);
          arrays.add(got);
          active.list=got;
          return got;
        }
      });
      patch(ctx.assert,"compareArray",{
        apply(fn,self,args) {
          advance("checkList");
          assert.equal(args.length,3,path);
          assert.equal(args[0],active.list,path);
          assert.notEqual(args[0],args[1],path);
          assert.deepEqual(Array.from(args[1]),[active.slot],path);
          checks++;
          return Reflect.apply(fn,self,args);
        }
      });
    }
    patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        const tag=order[active.index]==="checkTag";
        advance(tag?"checkTag":"checkGet");
        assert.equal(args.length,3,path);
        assert.equal(args[0],tag?active.tag:active.slot,path);
        assert.equal(args[1],args[0],path);
        checks++;
        return Reflect.apply(fn,self,args);
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:2400}),undefined,path);
    assert.equal(upper,undefined,path);
    assert.equal(calls,n,path);
    assert.equal(active.index,order.length,path);
    assert.equal(checks,n*order.filter(x=>x.startsWith("check")).length,path);
    assert.equal(arrays.size,withArray(kind)?n:0,path);
    return calls;
  } finally { for(const restore of undo) restore(); }
}
