import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/Intl/getCanonicalLocales/transformed-ext-canonical.js",{
    kind:"table",n:5,conflicts:3,
    sha256:"3d2bfcd7317fa52fdaec3a25d7cbd4bc94440a2adfa97c43cc60576828875242"
  }],
  ["test/intl402/Intl/getCanonicalLocales/transformed-ext-invalid.js",{
    kind:"bad",n:27,conflicts:0,
    sha256:"e29c14da46efd8fd4b2ee7f465212aafaef05fa17a2f883cc50e1a8dd94385e6"
  }],
  ["test/intl402/Intl/getCanonicalLocales/transformed-ext-valid.js",{
    kind:"extend",n:27,conflicts:19,
    sha256:"415b510ac2f90e73b0ca0d0c40a5de1c2fda9c10359b67204aac0ae162e2d9f6"
  }]
]);
export const intlTransformSite=path=>files.has(path);
export function intlTransformProfile(path) {
  if(files.has(path)) return files.get(path).kind==="bad"?"intlTransform":"intlTransformRFC";
}
export function intlTransformMetadata(row,profile) {
  const {path}=row,entry=files.get(path);
  assert.ok(entry,path);
  assert.equal(profile,intlTransformProfile(path),path);
  assert.equal(row.sha256,entry.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["testIntl.js"],["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

export function preflightIntlTransform(ctx,path) {
  const {kind,n}=files.get(path);
  assert.equal(typeof ctx.isCanonicalizedStructurallyValidLanguageTag,"function",path);
  if(kind!=="bad") {
    // Distinguish separated one-subtag and multi-subtag values, and
    // Annex C retention of a true-valued transformation field.
    for(const tag of ["de-t-m0-true","en-t-m0-din","und-t-s0-accents-publish"]) {
      assert.deepEqual(Array.from(ctx.Intl.getCanonicalLocales(tag)),[tag],path);
    }
  }
  return n;
}

export function traceIntlTransform(ctx,script,path) {
  const {kind,n,conflicts}=files.get(path);
  const invalid=kind==="bad", undo=[],seen=new Set(), allocated=new Set();
  let state=kind==="table"?"entries":"helper",table;
  let visits=0, affected=0,tag;
  function patch(obj,name,apply) {
    const desc=Object.getOwnPropertyDescriptor(obj,name);
    Object.defineProperty(obj,name,{...desc,value:new Proxy(desc.value,{apply})});
    undo.unshift(()=>Object.defineProperty(obj,name,desc));
  }
  function fresh(obj,proto) {
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.ok(!allocated.has(obj),path);
    allocated.add(obj);
  }
  function array(arr,count) {
    assert.ok(Array.isArray(arr),path);
    fresh(arr,ctx.Array.prototype);
    assert.deepEqual(Reflect.ownKeys(arr),[...Array.from({length:count},(_,i)=>String(i)),"length"],path);
    for(let k=0;k<count;k++)
      assert.deepEqual(Object.getOwnPropertyDescriptor(arr,k),
        {value:arr[k],enumerable:true,writable:true,configurable:true},path);
  }
  try {
    if(kind==="table") patch(ctx.Object,"entries",(fn,self,args)=>{
      assert.equal(state,"entries",path);
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      table=Object.entries(args[0]);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
      assert.equal(table.length,n,path);
      const result=Reflect.apply(fn,self,args);
      array(result,n);
      for(const pair of result) array(pair,2);
      assert.deepEqual(Array.from(result,pair=>Array.from(pair)),table,path);
      state="helper";
      return result;
    });
    patch(ctx,"isCanonicalizedStructurallyValidLanguageTag",(fn,self,args)=>{
      assert.equal(state,"helper",path);
      assert.equal(args.length,1,path);
      tag=args[0];
      assert.equal(typeof tag,"string",path);
      assert.ok(!seen.has(tag),path);
      seen.add(tag);
      if(table) assert.equal(tag,table[visits][1],path);
      const value=Reflect.apply(fn,self,args);
      assert.equal(value,!invalid,path);
      state="reference";
      return value;
    });
    patch(ctx,"assert",(fn,self,args)=>{
      assert.ok(!invalid,path);
      assert.equal(state,"reference",path);
      const label='"'+tag+'" is a canonical and structurally valid language tag.';
      assert.deepEqual(Array.from(args),[true,label],path);
      state="call";
      return Reflect.apply(fn,self,args);
    });
    patch(ctx.assert,"sameValue",(fn,self,args)=>{
      assert.equal(self,ctx.assert,path);
      if(invalid) {
        assert.equal(state,"reference",path);
        assert.deepEqual(Array.from(args),[false,false,'"'+tag+'" isn\'t a structurally valid language tag.'],path);
        state="throws";
      } else if(state==="length") {
        assert.deepEqual(Array.from(args),[1,1],path);
        state="element";
      } else {
        assert.equal(state,"element",path);
        assert.deepEqual(Array.from(args),[tag,tag],path);
        visits++;
        state="helper";
      }
      return Reflect.apply(fn,self,args);
    });
    patch(ctx.assert,"throws",(fn,self,args)=>{
      assert.equal(state,"throws",path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(args[2],tag,path);
      state="call";
      const result=Reflect.apply(fn,self,args);
      assert.equal(state,"caught",path);
      visits++;
      state="helper";
      return result;
    });
    patch(ctx.Intl,"getCanonicalLocales",(fn,self,args)=>{
      assert.equal(state,"call",path);
      assert.equal(self,ctx.Intl,path);
      const raw=table?table[visits][0]:tag;
      assert.deepEqual(Array.from(args),[raw],path);
      if(invalid) {
        try { Reflect.apply(fn,self,args); }
        catch(e) {
          fresh(e,ctx.RangeError.prototype);
          assert.equal(e.constructor,ctx.RangeError,path);
          state="caught";
          throw e;
        }
        assert.fail(path);
      }
      if(/-[a-z][0-9]-/i.test(raw)) affected++;
      const result=Reflect.apply(fn,self,args);
      array(result,1);
      assert.equal(result[0],tag,path);
      state="length";
      return result;
    });
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.equal(state,"helper",path);
    assert.equal(visits,n,path);
    assert.equal(affected,conflicts,path);
    return visits;
  } finally {for(const restore of undo) restore();}
}
