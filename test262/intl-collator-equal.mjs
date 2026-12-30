import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/Collator/prototype/compare/canonically-equivalent-strings.js","bb98af208c3ecc13a29649a6e60be2dcea2fc7281604d0f3b2ab027914920d85"]
]);
export const intlCollatorEqualSite=path=>paths.has(path);
export function intlCollatorEqualProfile(path) {
  if (paths.has(path)) return "intlCollatorEqual";
}
export function intlCollatorEqualMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlCollatorEqualProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function preflightIntlCollatorEqual(ctx,path) {
  assert.ok(paths.has(path),path);
  assert.equal(typeof ctx.Intl.Collator,"function",path);
  assert.equal(typeof ctx.String.prototype.normalize,"function",path);
  return 27;
}

function detail(s) {
  let hex="";
  for (let i=0;i<s.length;i++) hex+="\\u"+s.charCodeAt(i).toString(16).padStart(4,"0");
  return s+" ("+hex+")";
}

export function traceIntlCollatorEqual(ctx,script,path) {
  const count=preflightIntlCollatorEqual(ctx,path);
  const undo=[];
  const proto=ctx.Intl.Collator.prototype;
  const desc=Object.getOwnPropertyDescriptor(proto,"compare");
  let collator, native, wrapper, message, gets=0, done=0;
  try {
    hookNumberUnit(undo,ctx.Intl,"Collator",{construct(fn,args,newTarget) {
      assert.equal(collator,undefined,path);
      assert.equal(args.length,0,path);
      assert.equal(newTarget,ctx.Intl.Collator,path);
      collator=Reflect.construct(fn,args,newTarget);
      return collator;
    }},path);
    Object.defineProperty(proto,"compare",{...desc,get:new Proxy(desc.get,{
      apply(fn,self,args) {
        assert.equal(self,collator,path);
        assert.equal(args.length,0,path);
        assert.equal(gets++,done,path);
        const compare=Reflect.apply(fn,self,args);
        if (native===undefined) {
          native=compare;
          wrapper=new Proxy(native,{apply(target,receiver,xs) {
            assert.equal(receiver,collator,path);
            assert.equal(xs.length,2,path);
            assert.equal(ctx.i,done,path);
            assert.equal(ctx.pairs.length,count,path);
            assert.equal(ctx.pair,ctx.pairs[done],path);
            assert.deepEqual(Array.from(xs),Array.from(ctx.pair),path);
            assert.equal(message,undefined,path);
            const [a,b]=xs;
            assert.equal(typeof a,"string",path);
            assert.equal(typeof b,"string",path);
            assert.notEqual(a,b,path);
            assert.equal(a.normalize("NFD"),b.normalize("NFD"),path);
            const result=Reflect.apply(target,receiver,xs);
            assert.ok(Object.is(result,0),path);
            message="Collator.compare considers "+detail(a)+" ≠ "+detail(b)+".";
            return result;
          }});
        }
        assert.equal(native,compare,path);
        return wrapper;
      }
    })});
    undo.unshift(()=>Object.defineProperty(proto,"compare",desc));
    hookNumberUnit(undo,ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(typeof message,"string",path);
      assert.deepEqual(Array.from(args),[0,0,message],path);
      const out=Reflect.apply(fn,self,args);
      message=undefined;
      done++;
      return out;
    }},path);
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(message,undefined,path);
    assert.equal(gets,count,path);
    assert.equal(done,count,path);
    assert.equal(ctx.i,count,path);
    return done;
  } finally {
    for (const restore of undo) restore();
  }
}
