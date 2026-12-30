import assert from "node:assert/strict";
import {intlEach,intlRoster} from "./intl-each.mjs";

const files=new Map([
  ["test/intl402/Collator/taint-Object-prototype.js","f5fc3cf685549ee735fc30dbc11667686ae43f3cf89f03104fe4145a2d3a9296"],
  ["test/intl402/DateTimeFormat/taint-Object-prototype-date-time-components.js","ad2228bd44bbf580d2e90e1a2bb1630fcaab3524fff5c5493a80b93f3ad64fce"],
  ["test/intl402/DateTimeFormat/taint-Object-prototype-dayPeriod.js","0ab96ab16596f3841d2a2704a693406841a0660d16227f75c33646b64c6e248e"],
  ["test/intl402/DateTimeFormat/taint-Object-prototype-fractionalSecondDigits.js","68b50f4b171504cb685ef2bff41bd547fe8bbe04c93d89877ca33cf955b817f1"],
  ["test/intl402/DateTimeFormat/taint-Object-prototype.js","697548941d60aa6ddd154e06ad16c6c6cd8547004f4166ac738da228aefba257"],
  ["test/intl402/NumberFormat/taint-Object-prototype.js","832d7b45d31ca76c9f0d0c111ca38d9739b259af6c4e9b4d3ad0a5c662d906f0"],
  ["test/intl402/constructors-taint-Object-prototype-2.js","8ef202d6c5f278eaacfe0571f273745ccc693bd19566dacc80cc15b34679a203"],
  ["test/intl402/constructors-taint-Object-prototype.js","8d68c8f5a5081f3d6b77d9669095871f9cea403ad08ec2dcd3b9f8944a621b60"],
  ["test/intl402/default-locale-is-canonicalized.js","aa3f0dc1574bf05c4a9b8cc1102343f01ed2c757d78e3305cb46a87b90fbf17d"]
]);

export const intlPrototypeTaintSite=path=>files.has(path);

function scenario(path) {
  assert.ok(files.has(path),path);
  const name=path.split("/")[2];
  const owner=intlRoster.includes(name) ? name : null;
  if(path.endsWith("/default-locale-is-canonicalized.js")) return {owner,bases:[]};
  if(path.endsWith("/constructors-taint-Object-prototype-2.js"))
    return {owner,bases:["dataLocale","nu","ca","co","locale"]};
  if(!owner) return {owner,bases:["locale","extension","extensionIndex"]};
  if(owner==="Collator") return {owner,bases:["localeMatcher","kn","kf"]};
  if(path.endsWith("-date-time-components.js"))
    return {owner,bases:["weekday","era","year","month","day","hour","minute","second","timeZone"]};
  for(const key of ["dayPeriod","fractionalSecondDigits"]) {
    if(path.endsWith("-"+key+".js")) return {owner,bases:[key],feature:"Intl.DateTimeFormat-"+key};
  }
  return {owner,bases:["localeMatcher"]};
}

export function intlPrototypeTaintMetadata(row,profile) {
  const {path}=row, {feature}=scenario(path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlPrototypeTaint",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],feature ? [feature] : [],["testIntl.js"],["assert.js","sta.js","testIntl.js"],
      ["sloppy","strict"]],path);
}

// The supported locale data envelope is intentionally narrower than
// testIntl.js. No single locale or language is assumed. Check the default
// and the exact resolve mode before installing any prototype setters.
export function preflightIntlPrototypeTaint(ctx,path) {
  const {owner,bases}=scenario(path);
  const data=new Map();
  for(const name of owner ? [owner] : intlRoster) {
    const C=ctx.Intl[name];
    assert.equal(typeof C,"function",path);
    const locale=new C().resolvedOptions().locale;
    assert.equal(typeof locale,"string",path);
    assert.match(locale,/^(?:ab|af|de|en|ff|fr|pt|th|zu)(?:-(?:BR|CA|CD|RT|TH|US))?$/,path);
    assert.equal(ctx.isCanonicalizedStructurallyValidLanguageTag(locale),true,path);
    if(bases.length) {
      const options=new ctx.Object();
      options.localeMatcher="lookup";
      assert.equal(new C(undefined,options).resolvedOptions().locale,locale,path);
    }
    data.set(name,locale);
  }
  return data;
}

export function traceIntlPrototypeTaint(ctx,script,path) {
  const {owner,bases}=scenario(path), data=preflightIntlPrototypeTaint(ctx,path);
  const list=bases.flatMap(key=>[key,"__"+key,"_"+key,key+"_",key+"__"]);
  const proto=ctx.Object.prototype, undo=[], defs=[];
  let current, instance, phase="idle", calls=0, invoked=0, visits=0;
  for(const key of list) assert.ok(!Object.hasOwn(proto,key),path);
  assert.equal(new Set(list).size,list.length,path);

  function hook(target,key,hooks) {
    const d=Object.getOwnPropertyDescriptor(target,key);
    assert.equal(typeof d?.value,"function",path);
    Object.defineProperty(target,key,{...d,value:new Proxy(d.value,hooks)});
    undo.unshift(()=>Object.defineProperty(target,key,d));
  }
  function begin(name) {
    assert.equal(phase,"idle",path);
    assert.equal(defs.length,list.length,path);
    assert.equal(name,Array.from(data.keys())[visits],path);
    current=name;
    phase="construct";
    return ()=>{
      assert.equal(phase,"complete",path);
      assert.equal(invoked,0,path);
      ++visits;
      phase="idle";
    };
  }
  const leaf=(obj,key,value)=>{
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(obj,key),
      {value,writable:true,enumerable:true,configurable:true},path);
  };

  try {
    hook(ctx,"taintProperties",{
      apply(fn,self,args) {
        assert.equal(++calls,1,path);
        assert.equal(args.length,1,path);
        assert.deepEqual(Array.from(args[0]),bases,path);
        const r=Reflect.apply(fn,self,args);
        assert.equal(r,undefined,path);
        assert.equal(defs.length,list.length,path);
        return r;
      }
    });
    hook(ctx.Object,"defineProperty",{
      apply(fn,self,args) {
        const [obj,key,descriptor]=args;
        if(obj!==proto) return Reflect.apply(fn,self,args);
        assert.equal(calls,1,path);
        assert.equal(args.length,3,path);
        assert.equal(key,list[defs.length],path);
        const original=descriptor.set;
        assert.equal(typeof original,"function",path);
        assert.equal(original.length,1,path);
        assert.deepEqual(Reflect.ownKeys(descriptor),["set","enumerable","configurable"],path);
        const setter=new Proxy(original,{
          apply(target,receiver,values) { ++invoked; return Reflect.apply(target,receiver,values); }
        });
        descriptor.set=setter;
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,proto,path);
        const d={set:setter,get:undefined,enumerable:false,configurable:true};
        assert.deepEqual(Object.getOwnPropertyDescriptor(proto,key),d,path);
        defs.push([key,d]);
        return result;
      }
    });
    for(const name of data.keys()) {
      const C=ctx.Intl[name];
      hook(ctx.Intl,name,{
        construct(fn,args,target) {
          if(owner) begin(owner);
          assert.equal(phase,"construct",path);
          assert.equal(name,current,path);
          assert.equal(target,ctx.Intl[name],path);
          assert.equal(args.length,bases.length ? 2 : 0,path);
          if(bases.length) {
            assert.equal(args[0],undefined,path);
            assert.deepEqual(Reflect.ownKeys(args[1]),["localeMatcher"],path);
            leaf(args[1],"localeMatcher","lookup");
          }
          instance=Reflect.construct(fn,args,target);
          assert.equal(Object.getPrototypeOf(instance),fn.prototype,path);
          phase="resolve";
          return instance;
        }
      });
      hook(C.prototype,"resolvedOptions",{
        apply(fn,self,args) {
          assert.equal(phase,"resolve",path);
          assert.equal(name,current,path);
          assert.equal(self,instance,path);
          assert.equal(args.length,0,path);
          const out=Reflect.apply(fn,self,args);
          leaf(out,"locale",data.get(name));
          phase="read";
          return new Proxy(out,{ get(o,k,r) {
            assert.equal(k,"locale",path);
            assert.equal(phase,"read",path);
            phase="canonical";
            return Reflect.get(o,k,r);
          }});
        }
      });
    }
    hook(ctx,"isCanonicalizedStructurallyValidLanguageTag",{
      apply(fn,self,args) {
        assert.equal(phase,"canonical",path);
        assert.deepEqual(Array.from(args),[data.get(current)],path);
        const r=Reflect.apply(fn,self,args);
        assert.equal(r,true,path);
        phase="assert";
        return r;
      }
    });
    hook(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"index",path);
        const message='Default locale "'+data.get(current)+'" contains a Unicode locale extension sequence.';
        assert.deepEqual(Array.from(args),[-1,-1,message],path);
        const r=Reflect.apply(fn,self,args);
        phase="complete";
        return r;
      }
    });
    hook(ctx,"assert",{
      apply(fn,self,args) {
        assert.equal(phase,"assert",path);
        const locale=data.get(current);
        const message=bases.length ? (owner??"Constructor")+" returns invalid locale "+locale+"."
          : 'Default locale "'+locale+'" is not canonicalized and structurally valid language tag.';
        assert.deepEqual(Array.from(args),[true,message],path);
        const r=Reflect.apply(fn,self,args);
        phase=bases.length ? "complete" : "index";
        return r;
      }
    });
    if(owner) {
      assert.equal(script.runInContext(ctx,{timeout:2300}),undefined,path);
      assert.equal(phase,"complete",path);
      assert.equal(ctx.locale,data.get(owner),path);
      visits=1;
    } else intlEach(ctx,script,path,begin);
    assert.equal(calls,bases.length ? 1 : 0,path);
    assert.equal(invoked,0,path);
    assert.equal(visits,data.size,path);
    assert.equal(defs.length,list.length,path);
    for(const [key,d] of defs) assert.deepEqual(Object.getOwnPropertyDescriptor(proto,key),d,path);
    return visits;
  } finally {
    for(const restore of undo) restore();
    for(const [key] of defs) Reflect.deleteProperty(proto,key);
  }
}
