import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/Intl/getCanonicalLocales/canonicalized-tags.js",{
    kind:"names",n:19,
    sha256:"d58ea58a87df2d406ea77133819b85e577f8c3906b717bd65d354cb154f0156c"
  }],
  ["test/intl402/Intl/getCanonicalLocales/complex-language-subtag-replacement.js",{
    kind:"entries",n:4,
    sha256:"9d608179eb4eb60a6760d800a1a6365d90de8da895e3b115d37bc52ab43ecdff"
  }],
  ["test/intl402/Intl/getCanonicalLocales/complex-region-subtag-replacement.js",{
    kind:"entries",n:16,
    sha256:"c4ac099b51df9db80d748dbf69126b191669dfaf626b5f86adcedad7b4cfee32"
  }],
  ["test/intl402/Intl/getCanonicalLocales/preferred-grandfathered.js",{
    kind:"legacy",n:5,
    sha256:"f1306ea9857bf3fefa04afa5403ed19b2bd3b06eed890081422a6f6507e66673"
  }],
  ["test/intl402/Intl/getCanonicalLocales/preferred-variant.js",{
    kind:"names",n:1,
    sha256:"7b23649733b43ff0cc6b4f4a8ef9c7e32da6b1cd97c83ff0fec8cfba6e6d4bf3"
  }]
]);
export const intlTagBaseSite=path=>files.has(path);
export function intlTagBaseMetadata(row,profile) {
  const {path}=row,entry=files.get(path);
  assert.ok(entry,path);
  assert.equal(profile,"intlTagBase",path);
  assert.equal(entry.sha256,row.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["testIntl.js"],["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

export function preflightIntlTagBase(ctx,path) {
  const {n}=files.get(path);
  assert.equal(typeof ctx.isCanonicalizedStructurallyValidLanguageTag,"function",path);
  assert.equal(typeof ctx.Intl.getCanonicalLocales,"function",path);
  return n;
}

export function traceIntlTagBase(ctx,script,path) {
  const {kind,n}=files.get(path), entries=kind==="entries", legacy=kind==="legacy";
  const plan=entries?[]:legacy?["bad","bad","validate","convert"]:["validate","convert"];
  const undo=[],seen=new Set(),callbacks=new Set();
  let loop=0, checks=0, services=0, bad=0, pass=0, table, keys, rows, pending;
  let state="ready",last;
  function array(obj,count) {
    assert.ok(Array.isArray(obj),path);
    assert.ok(!seen.has(obj),path);
    seen.add(obj);
    assert.equal(Object.getPrototypeOf(obj),ctx.Array.prototype,path);
    assert.deepEqual(Reflect.ownKeys(obj),[...Array.from({length:count},(_,k)=>String(k)),"length"],path);
    for(let k=0;k<count;k++) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(obj,k),
        {value:obj[k],writable:true,enumerable:true,configurable:true},path);
    }
  }
  function patch(obj,key,apply) {
    const d=Object.getOwnPropertyDescriptor(obj,key);
    Object.defineProperty(obj,key,{...d,value:new Proxy(d.value,{apply})});
    undo.unshift(()=>Object.defineProperty(obj,key,d));
  }
  function enumerate(fn,self,args) {
    assert.equal(state,"ready",path);
    assert.equal(self,ctx.Object,path);
    assert.equal(args.length,1,path);
    assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
    if(pass===0) {
      table=args[0];
      rows=Object.entries(table);
      keys=rows.map(row=>row[0]);
      assert.equal(rows.length,n,path);
      for(const [key,value] of rows) {
        assert.equal(typeof value,"string",path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(table,key),
          {value,writable:true,enumerable:true,configurable:true},path);
      }
    }
    assert.equal(args[0],table,path);
    const result=Reflect.apply(fn,self,args);
    array(result,n);
    if(entries) {
      assert.equal(pass,0,path);
      for(const row of result) array(row,2);
      assert.deepEqual(Array.from(result,row=>Array.from(row)),rows,path);
      state="validate";
    } else {
      assert.equal(plan[loop],pass===0?"validate":"convert",path);
      assert.deepEqual(Array.from(result),keys,path);
      pending=result;
      state="loop";
    }
    pass++;
    return result;
  }
  try {
    patch(ctx.Object,entries?"entries":"getOwnPropertyNames",enumerate);
    if(!entries) patch(ctx.Array.prototype,"forEach",(fn,self,args)=>{
      if(state==="inside") return Reflect.apply(fn,self,args);
      const which=plan[loop],total=which==="bad"?(loop===0?17:4):n;
      assert.ok(which,path);
      if(which==="bad") {
        assert.equal(state,"ready",path);
        array(self,total);
      } else {
        assert.equal(state,"loop",path);
        assert.equal(self,pending,path);
      }
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"function",path);
      assert.ok(!callbacks.has(args[0]),path);
      callbacks.add(args[0]);
      let visited=0;
      const cb=new Proxy(args[0],{apply(body,receiver,actual) {
        assert.equal(receiver,undefined,path);
        assert.equal(actual.length,3,path);
        assert.equal(actual[0],self[visited],path);
        assert.equal(actual[1],visited,path);
        assert.equal(actual[2],self,path);
        assert.equal(typeof actual[0],"string",path);
        last=actual[0];
        state=which;
        const answer=Reflect.apply(body,receiver,actual);
        assert.equal(state,"visited",path);
        assert.equal(answer,undefined,path);
        visited++;
        return answer;
      }});
      const result=Reflect.apply(fn,self,[cb]);
      assert.equal(visited,total,path);
      assert.equal(result,undefined,path);
      state="ready";
      loop++;
      return result;
    });
    patch(ctx,"isCanonicalizedStructurallyValidLanguageTag",(fn,self,args)=>{
      const old=state==="bad";
      assert.ok(old||state==="validate",path);
      assert.deepEqual(Array.from(args),[old?last:rows[checks][1]],path);
      state="inside";
      const ok=Reflect.apply(fn,self,args);
      assert.equal(ok,!old,path);
      state=old?"refute":"confirm";
      return ok;
    });
    patch(ctx,"assert",(fn,self,args)=>{
      assert.equal(state,"confirm",path);
      const name=rows[checks][1];
      const message=entries?'"'+name+'" is a canonicalized and structurally valid language tag.':
        'Test data "'+name+'" is '+(legacy?"a":"not")+" canonicalized and structurally valid language tag.";
      assert.deepEqual(Array.from(args),[true,message],path);
      checks++;
      state=entries?"convert":"visited";
      return Reflect.apply(fn,self,args);
    });
    patch(ctx.Intl,"getCanonicalLocales",(fn,self,args)=>{
      assert.equal(state,"convert",path);
      assert.equal(self,ctx.Intl,path);
      assert.deepEqual(Array.from(args),[rows[services][0]],path);
      const result=Reflect.apply(fn,self,args);
      array(result,1);
      assert.equal(result[0],rows[services][1],path);
      state="length";
      return result;
    });
    patch(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(self,ctx.assert,path);
      if(state==="refute") {
        assert.deepEqual(Array.from(args),
          [false,false,'Test data "'+last+'" is not a structurally valid language tag.'],path);
        bad++;
        state="visited";
      } else if(state==="length") {
        assert.deepEqual(Array.from(args),[1,1],path);
        state="value";
      } else {
        assert.equal(state,"value",path);
        const expected=rows[services][1];
        assert.deepEqual(Array.from(args),[expected,expected],path);
        services++;
        state=entries?(services===n?"ready":"validate"):"visited";
      }
      return Reflect.apply(fn,self,args);
    });
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.equal(state,"ready",path);
    assert.equal(loop,plan.length,path);
    assert.equal(pass,entries?1:2,path);
    assert.equal(bad,legacy?21:0,path);
    assert.equal(services,n,path);
    assert.equal(checks,n,path);
    return services;
  } finally {for(const restore of undo) restore();}
}
