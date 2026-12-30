import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/Collator/default-options-object-prototype.js",{
    service:"Collator",profile:"intlEmptyOptions",features:[],count:2,
    sha256:"758a142c427460dcc9aae55f366e61d140399d85579e4fa778b47accec24f711",
    "props":{"sensitivity":"base"},"fields":{"sensitivity":"variant"}
  }],
  ["test/intl402/DateTimeFormat/default-options-object-prototype.js",{
    service:"DateTimeFormat",profile:"intlEmptyOptionsYear",features:[],count:2,
    sha256:"94bc66c7b79995efedc2e8b71b2cc83118402a362c50f3ca88f11e825c57c951",
    "props":{"year":"2-digit"},"fields":{}
  }],
  ["test/intl402/ListFormat/constructor/constructor/options-undefined.js",{
    service:"ListFormat",profile:"intlEmptyOptions",features:["Intl.ListFormat"],count:3,
    sha256:"0b9b601884be07997bf7509c7987eae6541c5cb0c9763a2b536c035a5600bd31",
    "throws":["type","style"],"fields":{"type":"conjunction","style":"long"}
  }],
  ["test/intl402/NumberFormat/default-options-object-prototype.js",{
    service:"NumberFormat",profile:"intlEmptyOptions",features:[],count:2,
    sha256:"64d7058501ce7345533b8ade351c11e45d88d33dd0694f2320e00dd6a68389dc",
    "props":{"maximumFractionDigits":1},"fields":{"maximumFractionDigits":3}
  }],
  ["test/intl402/PluralRules/default-options-object-prototype.js",{
    service:"PluralRules",profile:"intlEmptyOptionsPlural",features:[],count:1,
    sha256:"0d8dbc7f575afcee750281c78dac24a78c82042667e80a883c5fdede3b60737d",
    "props":{"type":"ordinal","notation":"compact"},"fields":{"type":"cardinal","notation":"standard"}
  }],
  ["test/intl402/RelativeTimeFormat/constructor/constructor/options-proto.js",{
    service:"RelativeTimeFormat",profile:"intlEmptyOptions",features:["Intl.RelativeTimeFormat"],count:1,
    sha256:"da43f169c427963897d93d2a701f57f53314f5161e7599daecdd8271362c38cb",
    "throws":["localeMatcher","minimumIntegerDigits","minimumFractionDigits","maximumFractionDigits","minimumSignificantDigits","maximumSignificantDigits","style","currency","currencyDisplay","useGrouping","type"],"nested":true
  }],
  ["test/intl402/RelativeTimeFormat/constructor/constructor/options-undefined.js",{
    service:"RelativeTimeFormat",profile:"intlEmptyOptions",features:["Intl.RelativeTimeFormat"],count:3,
    sha256:"edd45c653792ad26a6b330e9ec54433f9c8a8f0c1a9b67d0cddd5d848a5e3a08",
    "throws":["style","numeric"],"fields":{"style":"long","numeric":"always"}
  }],
  ["test/intl402/Segmenter/constructor/constructor/options-undefined.js",{
    service:"Segmenter",profile:"intlEmptyOptions",features:["Intl.Segmenter"],count:3,
    sha256:"151dc96c433e5de65c6241f644a773c933872ac7461c98a1ec31c03a298ca638",
    "throws":["localeMatcher","lineBreakStyle","granularity"],"fields":{"granularity":"grapheme"}
  }],
]);

export const emptyOptionsSite = path => files.has(path);

function plan(path) {
  const p=files.get(path);
  assert.ok(p,path);
  return p;
}

export function intlEmptyOptionsMetadata(row,profile) {
  const {path}=row,p=plan(path);
  assert.equal(profile,p.profile,path);
  assert.equal(row.sha256,p.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],p.features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function ownData(o,k,path) {
  const d=Object.getOwnPropertyDescriptor(o,k);
  assert.ok(d && Object.hasOwn(d,"value"),path+": "+k);
  assert.ok(d.writable && d.enumerable && d.configurable,path+": "+k);
  return d.value;
}

function clean(ctx,p,path) {
  for(const k of p.throws??Object.keys(p.props)) {
    assert.equal(Object.getOwnPropertyDescriptor(ctx.Object.prototype,k),undefined,path+": "+k);
  }
}

export function preflightIntlEmptyOptions(ctx,path) {
  const p=plan(path),C=ctx.Intl[p.service];
  assert.equal(typeof C,"function",path);
  clean(ctx,p,path);
  if(p.service==="DateTimeFormat") {
    const years=Array.from({length:2},()=>{
      const r=new C("en").resolvedOptions();
      return ownData(r,"year",path);
    });
    assert.ok(["numeric","2-digit"].includes(years[0]),path);
    assert.equal(years[1],years[0],path);
  }
  if(p.service==="PluralRules") {
    const r=new C("en").resolvedOptions();
    assert.equal(ownData(r,"type",path),"cardinal",path);
    assert.equal(ownData(r,"notation",path),"standard",path);
  }
  return p.count;
}

export function emptyOptionsCompletion(ctx,path,result) {
  const p=plan(path);
  if(p.nested) {
    assert.equal(Object.getPrototypeOf(result),ctx.Intl.RelativeTimeFormat.prototype,path);
    assert.equal(ctx.Intl.RelativeTimeFormat.prototype.resolvedOptions.call(result).style,"long",path);
  } else assert.equal(result,undefined,path);
}

// A second realm runs the unchanged source. For non-configurable accessors
// instrument the callable in the descriptor literal before defineProperties.
// The observer never reads a potentially poisoned key on an ordinary object.
export function traceIntlEmptyOptions(ctx,script,path) {
  const p=plan(path),C=ctx.Intl[p.service],base=ctx.Object.prototype;
  const undo=[],instances=[],records=[],traps=new Map();
  let year,commits=0,hits=0;
  clean(ctx,p,path);
  function patch(obj,key,hooks) {
    const d=Object.getOwnPropertyDescriptor(obj,key);
    Object.defineProperty(obj,key,{...d,value:new Proxy(d.value,hooks)});
    undo.unshift(()=>Object.defineProperty(obj,key,d));
  }
  function current() {
    if(p.throws) {
      assert.equal(commits,1,path);
      for(const key of p.throws) {
        const d=Object.getOwnPropertyDescriptor(base,key);
        assert.deepEqual(d,{get:traps.get(key),set:undefined,enumerable:false,configurable:false},path);
      }
    } else if(instances.length===0 && p.count===2) clean(ctx,p,path);
    else for(const [k,v] of Object.entries(p.props))
      assert.equal(ownData(base,k,path),v,path);
  }
  try {
    if(p.throws) patch(ctx.Object,"defineProperties",{
      apply(fn,self,args) {
        assert.equal(self,ctx.Object,path);
        assert.equal(args.length,2,path);
        const [dest,defs]=args;
        assert.equal(dest,base,path);
        assert.equal(commits++,0,path);
        assert.equal(instances.length,0,path);
        assert.deepEqual(Reflect.ownKeys(defs),p.throws,path);
        for(const k of p.throws) {
          const d=ownData(defs,k,path);
          assert.deepEqual(Reflect.ownKeys(d),["get"],path);
          const method=ownData(d,"get",path);
          assert.equal(typeof method,"function",path);
          const probe=new Proxy(method,{
            apply(target,receiver,list) {
              hits++;
              return Reflect.apply(target,receiver,list);
            }
          });
          Object.defineProperty(d,"get",{value:probe});
          traps.set(k,probe);
        }
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,dest,path);
        current();
        return out;
      }
    });
    patch(ctx.Intl,p.service,{
      construct(fn,args,target) {
        current();
        const i=instances.length;
        assert.ok(i<p.count,path);
        assert.equal(records.length,i,path);
        if(p.throws) {
          assert.equal(args.length,i,path);
          if(i) {
            assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
            assert.deepEqual(Reflect.ownKeys(args[0]),["length"],path);
            assert.equal(args[0].length,0,path);
          }
          if(i===2) assert.equal(args[1],undefined,path);
        } else {
          assert.equal(args.length,1,path);
          assert.equal(args[0],"en",path);
        }
        const object=Reflect.construct(fn,args,target);
        assert.equal(Object.getPrototypeOf(object),fn.prototype,path);
        assert.ok(!instances.includes(object),path);
        instances.push(object);
        return object;
      }
    });
    if(!p.nested) patch(C.prototype,"resolvedOptions",{
      apply(fn,self,args) {
        assert.equal(args.length,0,path);
        assert.equal(self,instances.at(-1),path);
        if(p.service!=="PluralRules") assert.equal(instances.length,records.length+1,path);
        const r=Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(r),base,path);
        assert.ok(!records.includes(r),path);
        for(const [k,v] of Object.entries(p.fields))
          assert.equal(ownData(r,k,path),v,path);
        if(p.service==="Segmenter") assert.ok(!Object.hasOwn(r,"lineBreakStyle"),path);
        if(p.service==="DateTimeFormat") {
          const actual=ownData(r,"year",path);
          assert.ok(["numeric","2-digit"].includes(actual),path);
          if(records.length===0) year=actual;
          else assert.equal(actual,year,path);
        }
        records.push(r);
        return r;
      }
    });
    const result=script.runInContext(ctx,{timeout:1800});
    if(p.nested) assert.equal(result,instances[0],path);
    else assert.equal(result,undefined,path);
    current();
    assert.equal(instances.length,p.count,path);
    assert.equal(records.length,p.nested?0:p.service==="PluralRules"?2:p.count,path);
    assert.equal(hits,0,path);
    return instances.length;
  } finally {
    for(const restore of undo) restore();
  }
}
