import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/Intl/getCanonicalLocales/canonicalized-unicode-ext-seq.js",{
    form:"either",positive:1,failures:0,
    sha256:"f28c103baf336c9519e12163a78ebbe4c0d57f7d59599f887a0331dc95e3e0df"
  }],
  ["test/intl402/Intl/getCanonicalLocales/grandfathered.js",{
    form:"matched",positive:4,failures:0,
    sha256:"e33732bc88592db8e60f72247566c9f49c4987614f540b9a795363faa0a1756f"
  }],
  ["test/intl402/Intl/getCanonicalLocales/non-iana-canon.js",{
    form:"fallback",positive:13,failures:0,
    sha256:"5e68545490c7cdc2c675ee2ba8495a30dddb9743f57f20b030f31e080adb8c63"
  }],
  ["test/intl402/Locale/constructor-tag.js",{
    form:"repeated",positive:22,failures:6,
    sha256:"678fd44514e01fe0ba93164eabfb77e7ac668a034ecaec215b62f2db4da079f8"
  }],
  ["test/intl402/Locale/constructor-unicode-ext-valid.js",{
    form:"once",positive:8,failures:0,
    sha256:"92d26f3d6f7c908a1205624faecd5f342b7dc6df8520b220dbaf1863036c8643"
  }]
]);

export const intlTagOrderSite=path=>files.has(path);
const locale=form=>form==="repeated"||form==="once";

export function intlTagOrderMetadata(row,profile) {
  const {path}=row, entry=files.get(path);
  assert.ok(entry,path);
  assert.equal(profile,"intlTagOrder",path);
  assert.equal(row.sha256,entry.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],locale(entry.form)?["Intl.Locale"]:[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function preflightIntlTagOrder(ctx,path) {
  const {form,positive,failures}=files.get(path);
  assert.equal(typeof (locale(form)?ctx.Intl.Locale.prototype.toString:ctx.Intl.getCanonicalLocales),"function",path);
  return positive+failures;
}

export function traceIntlTagOrder(ctx,script,path) {
  const {form,positive,failures}=files.get(path);
  const undo=[], allocated=new Set(), RealmArray=ctx.Array.prototype;
  let state=locale(form)?"entries":"get", index=0, rejected=0, rows, input, expected, instance;
  function patch(obj,name,hooks) {
    const desc=Object.getOwnPropertyDescriptor(obj,name);
    Object.defineProperty(obj,name,{...desc,value:new Proxy(desc.value,hooks)});
    undo.unshift(()=>Object.defineProperty(obj,name,desc));
  }
  function fresh(obj,proto) {
    assert.equal(Object.getPrototypeOf(obj),proto,path);
    assert.ok(!allocated.has(obj),path);
    allocated.add(obj);
  }
  function array(obj,n) {
    fresh(obj,RealmArray);
    assert.ok(Array.isArray(obj),path);
    assert.deepEqual(Reflect.ownKeys(obj),[...Array.from({length:n},(_,i)=>String(i)),"length"],path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(obj,"length"),
      {value:n,writable:true,enumerable:false,configurable:false},path);
    for(let i=0;i<n;i++) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(obj,i),
        {value:obj[i],writable:true,enumerable:true,configurable:true},path);
    }
  }
  try {
    patch(ctx.Object,"entries",{
      apply(fn,self,args) {
        assert.equal(state,"entries",path);
        assert.equal(self,ctx.Object,path);
        assert.equal(args.length,1,path);
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
        const table=Object.entries(args[0]);
        const result=Reflect.apply(fn,self,args);
        array(result,table.length);
        for(let i=0;i<table.length;i++){
          array(result[i],2);
          assert.deepEqual(Array.from(result[i]),table[i],path);
        }
        rows=form==="repeated"?table.flatMap(([key,value])=>[[value,value],[key,value]]):table;
        assert.equal(rows.length,positive,path);
        state="new";
        return result;
      }
    });
    patch(ctx.Intl,"Locale",{
      construct(fn,args,target) {
        assert.equal(target,ctx.Intl.Locale,path);
        assert.equal(args.length,1,path);
        assert.equal(typeof args[0],"string",path);
        if(state==="reject") {
          try { Reflect.construct(fn,args,target); }
          catch(error) {
            fresh(error,ctx.RangeError.prototype);
            assert.equal(error.constructor,ctx.RangeError,path);
            state="catch";
            throw error;
          }
          assert.fail(path);
        }
        assert.equal(state,"new",path);
        [input,expected]=rows[index];
        assert.equal(args[0],input,path);
        instance=Reflect.construct(fn,args,target);
        fresh(instance,fn.prototype);
        state="string";
        return instance;
      }
    });
    patch(ctx.Intl.Locale.prototype,"toString",{
      apply(fn,self,args) {
        assert.equal(state,"string",path);
        assert.equal(self,instance,path);
        assert.equal(args.length,0,path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,expected,path);
        state="assert";
        return result;
      }
    });
    patch(ctx.Intl,"getCanonicalLocales",{
      apply(fn,self,args) {
        assert.equal(state,"get",path);
        assert.equal(self,ctx.Intl,path);
        assert.equal(args.length,1,path);
        assert.equal(typeof args[0],"string",path);
        const list=Reflect.apply(fn,self,args);
        array(list,1);
        expected=list[0];
        assert.equal(typeof expected,"string",path);
        if(form==="either") {
          assert.equal(args[0],"it-u-nu-latn-ca-gregory",path);
          assert.equal(expected,"it-u-ca-gregory-nu-latn",path);
        }
        state="assert";
        return list;
      }
    });
    if(form==="either") patch(ctx,"assert",{
      apply(fn,self,args) {
        assert.equal(state,"either",path);
        assert.deepEqual(Array.from(args),[true],path);
        state="complete";
        return Reflect.apply(fn,self,args);
      }
    });
    patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(state,"assert",path);
        assert.equal(self,ctx.assert,path);
        const wanted=form==="either"?[1,1]:[expected,expected];
        if(form==="fallback") wanted.push("The value of Intl.getCanonicalLocales(tag)[0] equals the value of `canonical`");
        if(locale(form)) wanted.push('new Intl.Locale("'+input+'").toString() returns "'+expected+'"');
        assert.deepEqual(Array.from(args),wanted,path);
        const result=Reflect.apply(fn,self,args);
        index++;
        state=form==="either"?"either":index===positive?(failures?"throws":"complete"):locale(form)?"new":"get";
        return result;
      }
    });
    patch(ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(state,"throws",path);
        assert.equal(self,ctx.assert,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],ctx.RangeError,path);
        assert.equal(typeof args[1],"function",path);
        state="reject";
        const result=Reflect.apply(fn,self,args);
        assert.equal(state,"catch",path);
        state=++rejected===failures?"complete":"throws";
        return result;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(state,"complete",path);
    assert.equal(index,positive,path);
    assert.equal(rejected,failures,path);
    return index+rejected;
  } finally {for(const restore of undo) restore();}
}
