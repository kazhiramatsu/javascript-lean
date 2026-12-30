import assert from "node:assert/strict";
import { runInContext } from "node:vm";

const files=new Map([
  ["test/intl402/Locale/constructor-unicode-extension-uvalue-true.js",{
    suffix:"true",sha256:"6ec64f8df7983c9e724e0fa7e6d6d8e633afaa92dfba7c05d62c7603befe500b"
  }],
  ["test/intl402/Locale/constructor-unicode-extension-uvalue-yes.js",{
    suffix:"yes",sha256:"7d92f2c9873132c035cd40350ddb6fecda724cc43bffc8db4cb1a5fb2d172950"
  }]
]);
const letters="abcdefghijklmnopqrstuvwxyz";
const starts=letters+"0123456789";
const count=starts.length*letters.length;
const short=new Set(["kb","kc","kh","kk","kn"]);

export const intlUnicodeKeysSite=path=>files.has(path);

export function intlUnicodeKeysMetadata(row,profile) {
  const {path}=row,entry=files.get(path);
  assert.ok(entry,path);
  assert.equal(profile,"intlUnicodeKeys",path);
  assert.equal(row.sha256,entry.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function preflightIntlUnicodeKeys(ctx,path) {
  assert.ok(intlUnicodeKeysSite(path),path);
  assert.equal(typeof ctx.Intl.Locale.prototype.toString,"function",path);
  assert.equal(count,936,path);
  return count;
}

export function traceIntlUnicodeKeys(ctx,script,path) {
  const {suffix}=files.get(path);
  const proto=ctx.Intl.Locale.prototype,undo=[],seen=new Set(),receivers=new Set();
  const generators=runInContext("Object.getPrototypeOf((function*(){}).prototype)",ctx,{timeout:1000});
  let state="next",index=0,iterator,locale,input,expected;
  function patch(target,name,hooks) {
    const desc=Object.getOwnPropertyDescriptor(target,name);
    Object.defineProperty(target,name,{...desc,value:new Proxy(desc.value,hooks)});
    undo.unshift(()=>Object.defineProperty(target,name,desc));
  }
  try {
    patch(generators,"next",{
      apply(fn,self,args) {
        assert.equal(state,"next",path);
        if(index===0) iterator=self;
        assert.equal(self,iterator,path);
        assert.equal(args.length,0,path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result.done,index===count,path);
        if(result.done) {
          assert.equal(result.value,undefined,path);
          state="closed";
        } else {
          const key=starts[Math.floor(index/letters.length)]+letters[index%letters.length];
          assert.equal(result.value,key,path);
          assert.ok(!seen.has(key),path);
          seen.add(key);
          const base="en-u-"+key;
          input=base+"-"+suffix;
          expected=suffix==="true"||short.has(key)?base:input;
          state="new";
        }
        return result;
      }
    });
    patch(ctx.Intl,"Locale",{
      construct(fn,args,target) {
        assert.equal(state,"new",path);
        assert.equal(target,ctx.Intl.Locale,path);
        assert.deepEqual(Array.from(args),[input],path);
        locale=Reflect.construct(fn,args,fn);
        assert.equal(Object.getPrototypeOf(locale),proto,path);
        assert.ok(!receivers.has(locale),path);
        receivers.add(locale);
        state="string";
        return locale;
      }
    });
    patch(proto,"toString",{
      apply(fn,self,args) {
        assert.equal(state,"string",path);
        assert.equal(self,locale,path);
        assert.equal(args.length,0,path);
        const value=Reflect.apply(fn,self,args);
        assert.equal(value,expected,path+": "+input);
        state="compare";
        return value;
      }
    });
    patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(state,"compare",path);
        assert.equal(self,ctx.assert,path);
        const label='new Intl.Locale("'+input+'").toString() must be "'+expected+'"';
        assert.deepEqual(Array.from(args),[expected,expected,label],path);
        const result=Reflect.apply(fn,self,args);
        index++;
        state="next";
        return result;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.equal(state,"closed",path);
    assert.equal(index,count,path);
    assert.equal(seen.size,count,path);
    assert.equal(receivers.size,count,path);
    return index;
  } finally { for(const restore of undo) restore(); }
}
