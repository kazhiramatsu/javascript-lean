import assert from "node:assert/strict";

const paths = {
  "DisplayNames/prototype/resolvedOptions/return-object.js": {
    tags:["Intl.DisplayNames-v2","Reflect"], service:"DisplayNames", method:"resolvedOptions",
    data:true, props:["locale"], instances:[0,0,1,2]
  },
  "Locale/prototype/getTextInfo/output-object-keys.js": {
    tags:["Intl.Locale","Intl.Locale-info"], service:"Locale", method:"getTextInfo",
    data:true, props:["direction"], instances:[0,1]
  },
  "Locale/prototype/getWeekInfo/output-object-keys.js": {
    tags:["Reflect","Intl.Locale","Intl.Locale-info"], service:"Locale", method:"getWeekInfo",
    data:false, props:["firstDay","weekend"], instances:[0,1,2,3]
  },
  "PluralRules/prototype/resolvedOptions/pluralCategories.js": {
    tags:["Array.prototype.includes"], service:"PluralRules", method:"resolvedOptions",
    data:false, props:["pluralCategories"], instances:[0,0]
  }
};

export function probeRecordSite(path) {
  const key=path.replace(/^test\/intl402\//,"");
  return path !== key && Object.hasOwn(paths,key) ? paths[key] : undefined;
}

function plan(path) {
  const p=probeRecordSite(path);
  assert.ok(p,path);
  return p;
}

export function probeRecordMetadata(row,profile) {
  const p=plan(row.path);
  assert.equal(profile,p.data?"intlProbeRecordData":"intlProbeRecord",row.path);
  const includes=["propertyHelper.js","compareArray.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],p.tags,includes,["assert.js","sta.js",...includes],["sloppy","strict"]],row.path);
}

export function preflightIntlProbeRecord(ctx,path) {
  const p=plan(path);
  if (!p.data) return;
  if (p.service === "DisplayNames") {
    const r=new ctx.Intl.DisplayNames("en-US",{type:"language"}).resolvedOptions();
    assert.equal(r.locale,"en-US",path);
    return r.locale;
  }
  const r=new ctx.Intl.Locale("en").getTextInfo();
  assert.ok(r.direction==="ltr" || r.direction==="rtl",path);
  return r.direction;
}

const keys=["locale","style","type","fallback","languageDisplay"];
const order=["zero","one","two","few","many","other"];
const own=(o,k)=>Object.getOwnPropertyDescriptor(o,k);
function digit(n) {return Number.isInteger(n) && n >= 1 && n <= 7;}

// A second, initialized realm. Observe the real propertyHelper write,
// restoration and deletion on ordinary output objects.
export function traceIntlProbeRecord(ctx,script,path) {
  const p=plan(path);
  const marker=preflightIntlProbeRecord(ctx,path);
  const ctor=own(ctx.Intl,p.service), parent=ctor.value.prototype;
  const method=own(parent,p.method), helper=own(ctx,"verifyProperty");
  const receivers=[], results=[], seen=new Set();
  const arrays=[];
  let probes=0;
  function fresh(obj,proto) {
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.ok(!seen.has(obj),path);
    seen.add(obj);
  }
  const service=new Proxy(ctor.value,{
    construct(fn,args,target) {
      assert.equal(target,service,path);
      assert.equal(receivers.length,p.instances[results.length],path);
      const i=receivers.length;
      if (p.service === "Locale") {
        assert.deepEqual(Array.from(args),["en"],path);
      } else if (p.service === "DisplayNames") {
        assert.equal(args.length,2,path);
        assert.equal(args[0],i===0?"en-US":"en",path);
        assert.equal(args[1].type,"language",path);
        const expect=[{type:"language"},{localeMatcher:"lookup",type:"language"},
          {"0":42,chaos:"yes",random:"sure",type:"language"}];
        assert.deepEqual({...args[1]},expect[i],path);
      } else assert.equal(args.length,0,path);
      const made=Reflect.construct(fn,args,fn);
      fresh(made,parent);
      receivers.push(made);
      return made;
    }
  });
  const invoked=new Proxy(method.value,{
    apply(fn,self,args) {
      const j=results.length;
      assert.ok(j<p.instances.length,path);
      assert.equal(args.length,0,path);
      assert.equal(self,receivers[p.instances[j]],path);
      const value=Reflect.apply(fn,self,args);
      fresh(value,ctx.Object.prototype);
      if (p.method === "getTextInfo") {
        assert.deepEqual(Reflect.ownKeys(value),["direction"],path);
        assert.equal(value.direction,marker,path);
      } else if (p.method === "getWeekInfo") {
        assert.deepEqual(Reflect.ownKeys(value),["firstDay","weekend"],path);
        assert.ok(digit(value.firstDay),path);
        fresh(value.weekend,ctx.Array.prototype);
        const days=Array.from(value.weekend);
        assert.ok(days.length>0 && days.length<=7 && days.every(digit),path);
        assert.deepEqual(days,days.slice().sort(),path);
      } else if (p.service === "DisplayNames") {
        assert.deepEqual(Reflect.ownKeys(value),keys,path);
        if (j < 2) assert.equal(value.locale,marker,path);
      } else {
        const list=value.pluralCategories;
        fresh(list,ctx.Array.prototype);
        const categories=Array.from(list);
        assert.ok(categories.length>0,path);
        assert.deepEqual(categories,order.filter(x=>categories.includes(x)),path);
        if (j) assert.deepEqual(categories,arrays[0],path);
        arrays.push(categories);
      }
      results.push(value);
      return value;
    }
  });
  const probed=new Proxy(helper.value,{
    apply(fn,self,args) {
      const [receiver,key,d]=args;
      assert.equal(receiver,results[0],path);
      assert.equal(args.length,3,path);
      assert.equal(key,p.props[probes],path);
      const original=own(receiver,key);
      assert.ok(original && Object.hasOwn(original,"value"),path);
      const expected={writable:true,enumerable:true,configurable:true};
      if (key==="locale") expected.value=marker;
      assert.deepEqual({...d},expected,path);
      const r=Reflect.apply(fn,self,args);
      assert.equal(r,true,path);
      assert.equal(Object.hasOwn(receiver,key),false,path);
      probes++;
      return r;
    }
  });
  try {
    Object.defineProperty(ctx.Intl,p.service,{...ctor,value:service});
    Object.defineProperty(parent,p.method,{...method,value:invoked});
    Object.defineProperty(ctx,"verifyProperty",{...helper,value:probed});
    assert.equal(script.runInContext(ctx,{timeout:1800}),p.service==="PluralRules"?true:undefined,path);
    assert.equal(probes,p.props.length,path);
    assert.equal(results.length,p.instances.length,path);
    assert.equal(receivers.length,1+Math.max(...p.instances),path);
    return marker;
  } finally {
    Object.defineProperty(ctx,"verifyProperty",helper);
    Object.defineProperty(parent,p.method,method);
    Object.defineProperty(ctx.Intl,p.service,ctor);
  }
}
