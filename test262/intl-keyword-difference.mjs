import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { intlKeywordMetadata, preflightIntlKeyword } from "./intl-keyword.mjs";

const prefix="test/intl402/Locale/prototype/";
const paths=new Map([
  [prefix+"calendar/canonicalize-case.js", {field:"calendar",first:"gregory"}],
  [prefix+"collation/canonicalize-case.js", {field:"collation",first:"phonebk"}],
  [prefix+"numberingSystem/canonicalize-case.js", {field:"numberingSystem",first:"latn"}],
  [prefix+"getCollations/preferred-from-unicode-extension-true-empty.js",
    {field:"collation",method:"getCollations",tag:"und-u-co"}],
  [prefix+"getNumberingSystems/preferred-from-unicode-extension-true-empty.js",
    {field:"numberingSystem",method:"getNumberingSystems",tag:"und-u-nu"}]
]);

export const intlKeywordDifferenceSite=path=>paths.has(path);

export function intlKeywordDifferenceMetadata(row,profile) {
  assert.equal(profile,"intlKeywordDifference",row.path);
  assert.ok(intlKeywordDifferenceSite(row.path),row.path);
  intlKeywordMetadata(row,"intlKeyword");
}

function checks(path) {
  assert.ok(intlKeywordDifferenceSite(path),path);
  const {field,first,tag}=paths.get(path);
  if(tag) return [{tag,actual:"true",expected:"",label:field+' with locale "'+tag+'"'}];
  return [first,"unknown"].map((expected,index)=>{
    const input=expected.toUpperCase();
    const label='new Intl.Locale("de", {'+field+': "'+input+'"}).'+field;
    return {tag:"de",input,expected,actual:index===0?expected:input,label};
  });
}

export function intlKeywordDifferenceMessage(path) {
  const {label,actual,expected}=checks(path).at(-1);
  return label+' Expected SameValue(«"'+actual+'"», «"'+expected+'"») to be true';
}

// Check the first failing assertion twice. The second execution must also
// prove that the preceding assertions, if any, did run and that a later
// array comparison did not run. The source makes no assertion about the
// returned array before the failing getter comparison.
export function observeIntlKeywordDifference(row,source,harness,mode) {
  const {path}=row;
  intlKeywordDifferenceMetadata(row,"intlKeywordDifference");
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
  const message=intlKeywordDifferenceMessage(path);
  function fresh() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for(const file of row.harness)
      new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  function failure(ctx,last) {
    const proto=ctx.Test262Error.prototype;
    assert.throws(()=>script.runInContext(ctx,{timeout:2400}),
      e=>Object.getPrototypeOf(e)===proto && e.message===message && (!last || e===last()),path);
  }
  failure(fresh());
  const ctx=fresh();
  assert.equal(preflightIntlKeyword(ctx,path),4,path);
  const {field,method}=paths.get(path),steps=checks(path);
  const proto=ctx.Intl.Locale.prototype,undo=[],seen=new Set(),events=[];
  let index=0,receiver,failed;
  function patch(obj,key,handler,kind="value") {
    const desc=Object.getOwnPropertyDescriptor(obj,key);
    Object.defineProperty(obj,key,{...desc,[kind]:new Proxy(desc[kind],handler)});
    undo.unshift(()=>Object.defineProperty(obj,key,desc));
  }
  try {
    if(!method) patch(ctx.String.prototype,"toUpperCase",{
      apply(fn,self,args) {
        const step=steps[index];
        assert.equal(self,step.expected,path);
        assert.equal(args.length,0,path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,step.input,path);
        events.push("upper");
        return out;
      }
    });
    patch(ctx.Intl,"Locale",{
      construct(fn,args,target) {
        const step=steps[index];
        assert.equal(target,ctx.Intl.Locale,path);
        assert.equal(args.length,method?1:2,path);
        assert.equal(args[0],step.tag,path);
        if(!method) {
          assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(args[1]),[field],path);
          assert.equal(Object.getOwnPropertyDescriptor(args[1],field).value,step.input,path);
        }
        receiver=Reflect.construct(fn,args,fn);
        assert.equal(Object.getPrototypeOf(receiver),proto,path);
        assert.ok(!seen.has(receiver),path);
        seen.add(receiver);
        events.push("new");
        return receiver;
      }
    });
    if(method) {
      patch(proto,method,{
        apply(fn,self,args) {
          assert.equal(self,receiver,path);
          assert.equal(args.length,0,path);
          const list=Reflect.apply(fn,self,args);
          assert.ok(Array.isArray(list),path);
          assert.equal(Object.getPrototypeOf(list),ctx.Array.prototype,path);
          events.push("list");
          return list;
        }
      });
      patch(ctx.assert,"compareArray",{ apply() { assert.fail(path+": unexpected array comparison"); } });
    }
    patch(proto,field,{
      apply(fn,self,args) {
        assert.equal(self,receiver,path);
        assert.equal(args.length,0,path);
        const value=Reflect.apply(fn,self,args);
        assert.equal(value,steps[index].actual,path);
        events.push("get");
        return value;
      }
    },"get");
    patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        const {actual,expected,label}=steps[index++];
        assert.equal(self,ctx.assert,path);
        assert.deepEqual(Array.from(args),[actual,expected,label],path);
        if(index<steps.length) {
          const result=Reflect.apply(fn,self,args);
          events.push("passed");
          return result;
        }
        try { return Reflect.apply(fn,self,args); }
        catch(e) { failed=e; events.push("failed"); throw e; }
      }
    });
    failure(ctx,()=>failed);
    assert.equal(Object.getPrototypeOf(failed),ctx.Test262Error.prototype,path);
    assert.equal(failed.message,message,path);
    assert.deepEqual(events,method?["new","list","get","failed"]:
      ["upper","new","get","passed","upper","new","get","failed"],path);
    assert.equal(index,steps.length,path);
    assert.equal(seen.size,steps.length,path);
    return seen.size;
  } finally { for(const restore of undo) restore(); }
}
