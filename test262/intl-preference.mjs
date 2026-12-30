import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/Locale/constructor-options-casefirst-valid.js",{
    field:"caseFirst",kind:"case",n:15,
    sha256:"abb926d4d19763f5a4bf6169b2d156714c8300aac95b73b185026a259eac4449"
  }],
  ["test/intl402/Locale/constructor-options-hourcycle-valid.js",{
    field:"hourCycle",kind:"hour",n:20,
    sha256:"ab8ee2541c2e2cba74b8c38be7eea57f90cdbd58be1e3ac8c50a6f04851f19b0"
  }],
  ["test/intl402/Locale/constructor-options-numeric-undefined.js",{
    field:"numeric",kind:"missing",n:3,
    sha256:"df2e3eeab1d34aae0cdd35e65e7495c9616b5d11aeb01d8ab0827fddd3a190d0"
  }],
  ["test/intl402/Locale/constructor-options-numeric-valid.js",{
    field:"numeric",kind:"flag",n:24,
    sha256:"1b2f6279e7c2187178a129266f020cece44c1a4e0099c27ddeec46ed8cfb90e0"
  }]
]);

export const intlPreferenceSite=path=>files.has(path);

export function intlPreferenceProfile(path) {
  if(files.has(path)) return files.get(path).kind==="hour"?"intlPreference":"intlPreferenceFeature";
}

export function intlPreferenceMetadata(row,profile) {
  const {path}=row,p=files.get(path);
  assert.ok(p,path);
  assert.equal(profile,intlPreferenceProfile(path),path);
  assert.equal(row.sha256,p.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// kf and kn are optional. Neither a missing getter nor an ignored option
// qualifies for the conditional claim. Verify a separate witness before
// enabling the original harness calls.
export function preflightIntlPreference(ctx,path) {
  const {field,n}=files.get(path),Locale=ctx.Intl.Locale;
  const [value,tag]=field==="hourCycle"?["h12","en-u-hc-h12"]:
    field==="caseFirst"?["lower","en-u-kf-lower"]:[true,"en-u-kn"];
  const desc=Object.getOwnPropertyDescriptor(Locale.prototype,field);
  assert.equal(typeof desc?.get,"function",path);
  assert.equal(desc.set,undefined,path);
  const p=new Locale("en",{[field]:value});
  assert.equal(p[field],value,path);
  assert.equal(p.toString(),tag,path);
  return n;
}

const special=Symbol("custom");
function plan(kind) {
  switch(kind) {
    case "hour": return {
      tags:["en","en-u-hc-h00","en-u-hc-h12","en-u-hc-h00"],
      inputs:["h11","h12","h23","h24",special],
      custom:"h24",
      effects:["init","ctor","label","ctor","label","ctor","label","ctor","label"]
    };
    case "case": return {
      tags:["en","en-u-kf-lower","en-u-kf-lower"],
      inputs:["upper","lower","false",false,special],
      custom:false,
      effects:["init","ctor","label","ctor","label","ctor"]
    };
    default: return {
      tags:["en","en-u-kn-true","en-u-kf-lower"],
      inputs:kind==="flag"?[false,true,null,0,0.5,"true","false",special]:[undefined],
      effects:kind==="flag"?["label","label","label"]:[]
    };
  }
}

export function traceIntlPreference(ctx,script,path) {
  const {field,kind,n}=files.get(path);
  const {tags,inputs,custom,effects}=plan(kind);
  const proto=ctx.Intl.Locale.prototype,word=field!=="numeric";
  const undo=[],calls=[],receivers=new Set(),bags=new Set();
  let index=0,init=0,stage="start",object,locale,expected,seen;
  function patch(o,key,hooks,what="value") {
    const saved=Object.getOwnPropertyDescriptor(o,key);
    Object.defineProperty(o,key,{...saved,[what]:new Proxy(saved[what],hooks)});
    undo.unshift(()=>Object.defineProperty(o,key,saved));
  }
  function checkInput(value) {
    const input=inputs[Math.floor(index/tags.length)];
    if(input!==special) return assert.equal(value,input,path);
    if(object!==undefined) return assert.equal(value,object,path);
    object=value;
    const property=word?"toString":"valueOf";
    assert.equal(Object.getPrototypeOf(object),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(object),[property],path);
    patch(object,property,{
      apply(fn,self,args) {
        assert.ok(word,path+": ToBoolean invoked valueOf");
        assert.equal(self,object,path);
        assert.equal(args.length,0,path);
        calls.push(stage);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,custom,path);
        return out;
      }
    });
  }
  try {
    if(word) patch(ctx,"String",{
      apply(fn,self,args) {
        assert.equal(index%tags.length,0,path);
        assert.equal(stage,"start",path);
        assert.equal(args.length,1,path);
        checkInput(args[0]);
        stage="init";
        const result=Reflect.apply(fn,self,args);
        const text=String(object!==undefined?custom:args[0]);
        assert.equal(result,text,path);
        init++;
        stage="option";
        return result;
      }
    });
    if(kind==="flag") patch(ctx.Object.prototype,"toString",{
      apply(fn,self,args) {
        if(object!==undefined && self===object) {
          assert.equal(args.length,0,path);
          calls.push(stage);
        }
        return Reflect.apply(fn,self,args);
      }
    });
    patch(ctx.Intl,"Locale",{
      construct(fn,args,target) {
        const at=index%tags.length,getter=at===tags.length-1;
        assert.equal(stage,word?"option":"start",path);
        assert.equal(target,ctx.Intl.Locale,path);
        assert.equal(args.length,2,path);
        const [tag,bag]=args;
        assert.equal(tag,tags[at],path);
        assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(bag),[field],path);
        assert.equal(bags.has(bag),kind==="missing"&&index>0,path);
        bags.add(bag);
        const value=Object.getOwnPropertyDescriptor(bag,field).value;
        checkInput(value);
        const string=object!==undefined?String(custom):String(value);
        const slot=word?string:Boolean(value);
        const output=word?(kind==="hour"?"en-u-hc-":"en-u-kf-")+slot:
          kind==="missing"?(at===0?"en":"en-u-kn"):(slot?"en-u-kn":"en-u-kn-false");
        expected=getter?slot:output;
        let reads=0;
        const options=new Proxy(bag,{
          get(obj,key,r) {
            if(key===field) reads++;
            return Reflect.get(obj,key,r);
          }
        });
        stage="ctor";
        locale=Reflect.construct(fn,[tag,options],fn);
        assert.equal(reads,1,path);
        assert.equal(Object.getPrototypeOf(locale),proto,path);
        assert.ok(!receivers.has(locale),path);
        receivers.add(locale);
        stage=getter?"get":"tag";
        return locale;
      }
    });
    for(const [key,action,what] of [[field,"get","get"],["toString","tag","value"]]) {
      patch(proto,key,{
        apply(fn,self,args) {
          assert.equal(stage,action,path);
          assert.equal(self,locale,path);
          assert.equal(args.length,0,path);
          const out=Reflect.apply(fn,self,args);
          assert.equal(out,expected,path);
          seen=out;
          stage="label";
          return out;
        }
      },what);
    }
    patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(stage,"label",path);
        assert.equal(self,ctx.assert,path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],seen,path);
        assert.equal(args[1],expected,path);
        assert.equal(typeof args[2],"string",path);
        assert.ok(args[2].includes(tags[index%tags.length]),path);
        const done=Reflect.apply(fn,self,args);
        index++;
        stage=word&&index%tags.length!==0?"option":"start";
        return done;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:2400}),undefined,path);
    assert.equal(stage,"start",path);
    assert.equal(index,n,path);
    assert.equal(init,word?inputs.length:0,path);
    assert.equal(receivers.size,n,path);
    assert.equal(bags.size,kind==="missing"?1:n,path);
    assert.deepEqual(calls,effects,path);
    return index;
  } finally { for(const restore of undo) restore(); }
}
