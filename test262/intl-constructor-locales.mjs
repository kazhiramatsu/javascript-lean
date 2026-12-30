import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/DurationFormat/constructor-locales-valid.js",{
    service:"DurationFormat",features:["Intl.DurationFormat"],
    sha256:"151f2de8fa1a4a18fc717874663650eda473d11bed4203b2c8867a9d2fa16c71"
  }],
  ["test/intl402/ListFormat/constructor/constructor/locales-valid.js",{
    service:"ListFormat",features:["Intl.ListFormat"],
    sha256:"6613ce16996541126494067d4093c82bdc71e0ac82dbde9f77ca4f5ae374f263"
  }],
  ["test/intl402/RelativeTimeFormat/constructor/constructor/locales-valid.js",{
    service:"RelativeTimeFormat",features:["Intl.RelativeTimeFormat"],
    sha256:"fc9e7fa86f86bf819ed5abe42f462cd1dfce8d6d03263bb81753bc34ad873e06"
  }],
  ["test/intl402/Segmenter/constructor/constructor/locales-valid.js",{
    service:"Segmenter",features:["Intl.Segmenter","Array.prototype.includes"],
    sha256:"b251beefe9f9ab299820090bede72f096ae1bbc89851575114d941c22bb4b2c3"
  }],
]);

function plan(path) {
  const p=files.get(path);
  assert.ok(p,path);
  return p;
}

export const intlConstructorLocalesSite=path=>files.has(path);

export function intlConstructorLocalesMetadata(row,profile) {
  const {path}=row,p=plan(path);
  assert.equal(profile,"intlConstructorLocales",path);
  assert.equal(row.sha256,p.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],p.features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const orders=["lookup","best fit"];
function schedule(service,home) {
  const segmenter=service==="Segmenter",duration=service==="DurationFormat";
  const order=duration||service==="ListFormat"?orders:orders.slice().reverse();
  const r=[{main:true,expected:[home]}];
  function add(input,canonical,expected,choices=order) {
    for(const matcher of choices) r.push({input,canonical,expected,matcher});
  }
  add(undefined,[],[home]);
  add("EN",["en"],["en"]);
  add([],[],[home]);
  if(segmenter) {
    add(["sr"],["sr"],["sr"]);
    add(["fr","ar"],["fr","ar"],["fr","ar"]);
    add(["xyz","ar"],["xyz","ar"],["ar"]);
  }
  add(["en","EN"],["en"],["en"]);
  add(["EN","en"],["en"],["en"]);
  add({0:"DE",length:0},[],[home]);
  add({0:"DE",length:1},["de"],["de"]);
  if(segmenter) {
    add({0:"ja",1:"fr"},[],[home]);
    add({1:"ja",2:"fr"},[],[home]);
  }
  if(!duration) {
    add(["en-GB-oed"],undefined,undefined);
    add(["x-private"],undefined,undefined,["lookup"]);
  }
  return r;
}

// Check the exact finite domain used by Matches independently of the
// Script's raw inputs. The default can vary across engines and realms.
function prepare(ctx,path) {
  const {service}=plan(path),C=ctx.Intl[service];
  const segmenter=service==="Segmenter";
  const known=segmenter?["en","de","sr","fr","ar"]:["en","de"];
  const home=new C().resolvedOptions().locale;
  assert.equal(typeof home,"string",path);
  assert.ok(home.length>0,path);
  for(const localeMatcher of orders) {
    const options={localeMatcher};
    assert.deepEqual(Array.from(C.supportedLocalesOf(known,options)),known,path);
    if(segmenter) assert.deepEqual(Array.from(C.supportedLocalesOf(["xyz"],options)),[],path);
    const probes=[[],["en"],["de"]];
    if(segmenter) probes.push(["sr"],["fr","ar"],["xyz","ar"]);
    for(const tags of probes) {
      assert.deepEqual(Array.from(ctx.Intl.getCanonicalLocales(tags)),tags,path);
      const first=tags.find(x=>known.includes(x))??home;
      assert.equal(new C(tags,options).resolvedOptions().locale,first,path);
    }
  }
  return schedule(service,home);
}

export function preflightIntlConstructorLocales(ctx,path) {
  return prepare(ctx,path).length;
}

function observe(ctx,path,record,actual,events) {
  const input=record.input;
  if(!input || typeof input==="string") {
    assert.equal(actual,input,path);
    return actual;
  }
  const array=Array.isArray(input);
  assert.equal(Array.isArray(actual),array,path);
  assert.equal(Object.getPrototypeOf(actual),array?ctx.Array.prototype:ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(actual),Reflect.ownKeys(input),path);
  for(const k of Reflect.ownKeys(input)) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(actual,k),Object.getOwnPropertyDescriptor(input,k),path);
  }
  return new Proxy(actual,{
    get(o,k,self) { events.push("get "+String(k)); return Reflect.get(o,k,self); },
    has(o,k) { events.push("has "+String(k)); return Reflect.has(o,k); }
  });
}

function reads(r) {
  const events=[],a=r.input;
  if(a && typeof a==="object") {
    events.push("get length");
    for(let k=0;k<(a.length??0);k++) events.push("has "+k,"get "+k);
  }
  if(r.expected) events.push("matcher");
  return events;
}

export function traceIntlConstructorLocales(ctx,script,path) {
  const {service}=plan(path),C=ctx.Intl[service],segmenter=service==="Segmenter";
  const runs=prepare(ctx,path),undo=[],instances=new Set(),results=new Set();
  let offset=0,checks=0,errors=0,active,thrown,previous;
  function patch(obj,k,hooks) {
    const d=Object.getOwnPropertyDescriptor(obj,k);
    Object.defineProperty(obj,k,{...d,value:new Proxy(d.value,hooks)});
    undo.unshift(()=>Object.defineProperty(obj,k,d));
  }
  try {
    patch(ctx.Intl,service,{
      construct(fn,args,target) {
        const r=runs[offset++],events=[];
        assert.ok(r && !active,path);
        assert.equal(target,ctx.Intl[service],path);
        assert.equal(args.length,r.main?0:2,path);
        const actual=[];
        if(!r.main) {
          const [raw,options]=args;
          if(offset>2 && r.input===runs[offset-2].input) assert.equal(raw,previous,path);
          previous=raw;
          if(r.expected) assert.deepEqual(Array.from(ctx.Intl.getCanonicalLocales(raw)),r.canonical,path);
          assert.deepEqual(Reflect.ownKeys(options),["localeMatcher"],path);
          assert.equal(Object.getPrototypeOf(options),ctx.Object.prototype,path);
          assert.equal(options.localeMatcher,r.matcher,path);
          actual.push(observe(ctx,path,r,raw,events),new Proxy(options,{
            get(o,k,self) {
              if(k==="localeMatcher") events.push("matcher");
              else assert.ok(r.expected && events.includes("matcher"),path+": "+String(k));
              return Reflect.get(o,k,self);
            }
          }));
        }
        let value;
        try { value=Reflect.construct(fn,actual,target); }
        catch(e) {
          assert.equal(r.expected,undefined,path);
          assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
          assert.deepEqual(events,reads(r),path);
          assert.equal(thrown,undefined,path);
          thrown=e;
          throw e;
        }
        assert.ok(r.expected,path);
        assert.deepEqual(events,r.main?[]:reads(r),path);
        assert.ok(!instances.has(value),path);
        assert.equal(Object.getPrototypeOf(value),C.prototype,path);
        instances.add(value);
        active={value,r};
        return value;
      }
    });
    patch(C.prototype,"resolvedOptions",{
      apply(fn,self,args) {
        assert.equal(args.length,0,path);
        assert.equal(self,active.value,path);
        assert.equal(active.locale,undefined,path);
        const result=Reflect.apply(fn,self,args);
        assert.ok(!results.has(result),path);
        results.add(result);
        assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
        const locale=result.locale;
        assert.deepEqual(Object.getOwnPropertyDescriptor(result,"locale"),
          {value:locale,writable:true,enumerable:true,configurable:true},path);
        assert.equal(locale,active.r.expected[0],path);
        active.locale=locale;
        if(active.r.main) active=undefined;
        return result;
      }
    });
    if(segmenter) {
      patch(ctx.Array.prototype,"includes",{
        apply(fn,self,args) {
          if(!active?.locale) return Reflect.apply(fn,self,args);
          assert.equal(active.member,undefined,path);
          assert.deepEqual(Array.from(self),active.r.expected,path);
          assert.deepEqual(Array.from(args),[active.locale],path);
          active.member=Reflect.apply(fn,self,args);
          return active.member;
        }
      });
      patch(ctx,"assert",{
        apply(fn,self,args) {
          assert.equal(active.member,true,path);
          assert.equal(args.length,2,path);
          assert.equal(args[0],true,path);
          checks++;
          active=undefined;
          return Reflect.apply(fn,self,args);
        }
      });
    } else patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(args.length,3,path);
        assert.equal(args[0],active.locale,path);
        assert.equal(args[1],active.r.expected[0],path);
        assert.equal(typeof args[2],"string",path);
        checks++;
        active=undefined;
        return Reflect.apply(fn,self,args);
      }
    });
    patch(ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(args.length,3,path);
        assert.equal(args[0],ctx.RangeError,path);
        assert.equal(thrown,undefined,path);
        const out=Reflect.apply(fn,self,args);
        assert.ok(thrown,path);
        thrown=undefined;
        errors++;
        return out;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
    assert.equal(offset,runs.length,path);
    assert.equal(checks,segmenter?24:14,path);
    assert.equal(errors,service==="DurationFormat"?0:3,path);
    assert.equal(instances.size,checks+1,path);
    assert.equal(results.size,instances.size,path);
    assert.equal(active,undefined,path);
    assert.equal(thrown,undefined,path);
    return offset;
  } finally { for(const restore of undo) restore(); }
}
