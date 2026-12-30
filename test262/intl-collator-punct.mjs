import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const entries=[
  ["test/intl402/Collator/prototype/compare/ignorePunctuation.js","e6570d7394c14942b96c133aea655f2cdfd4c1137f541bf13105d9e3b87e772c"],
  ["test/intl402/Collator/prototype/resolvedOptions/ignorePunctuation-default.js","947f030de210284f0b66395eac6a622cc48dd0e84b4fb7276093c284365c73b1"],
  ["test/intl402/Collator/prototype/resolvedOptions/ignorePunctuation-not-default.js","17b9be7609d9a0bebbd8a80e39fcec846d2e8572cc5371385728d99a44e05bb2"]
];
const paths=new Map(entries);
const [[compare],[defaults],[override]]=entries;
export const intlCollatorPunctSite=path=>paths.has(path);
export function intlCollatorPunctProfile(path) {
  if (path===compare) return "intlCollatorPunctScale";
  if (path===defaults) return "intlCollatorPunctDefaults";
  if (path===override) return "intlCollatorPunct";
}
export function intlCollatorPunctMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlCollatorPunctProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const locales=[["en","English",false],["th","Thai",true],["ja","Japanese",false]];
const marks=[[" ","space"],["*","star"]];
const field="ignorePunctuation";
const descriptor=value=>({value,writable:true,enumerable:true,configurable:true});

function requests(path) {
  assert.ok(paths.has(path),path);
  return locales.flatMap(([lang,title,fallback])=>{
    const calls=path===defaults?[undefined]:path===compare?[undefined,true,false]:[true,false];
    return calls.map(input=>({lang,title,fallback,input}));
  });
}

export function preflightIntlCollatorPunct(ctx,path) {
  const list=requests(path);
  for (const [lang,,fallback] of locales) {
    if (path===defaults) {
      assert.equal(new ctx.Intl.Collator(lang).resolvedOptions()[field],fallback,path+" "+lang);
    } else if (path===compare) {
      // This profile does not assume a particular default per locale.
      for (const b of [true,false]) {
        const c=new ctx.Intl.Collator(lang,{[field]:b});
        assert.equal(c.resolvedOptions()[field],b,path);
        for (const [mark,name] of marks) {
          const score=c.compare("",mark);
          assert.equal(score,b?0:-1,path+" "+lang+" "+name+" "+b);
        }
      }
    }
  }
  return list.length*(path===compare?marks.length:1);
}

export function traceIntlCollatorPunct(ctx,script,path) {
  const wanted=preflightIntlCollatorPunct(ctx,path);
  const actions=requests(path),undo=[],instances=new Set(),outputs=new Set();
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const proto=ctx.Intl.Collator.prototype;
  const getter=Object.getOwnPropertyDescriptor(proto,"compare");
  let state, done=0;
  try {
    hook(ctx.Intl,"Collator",{construct(fn,args,newTarget) {
      assert.equal(state,undefined,path);
      const request=actions.shift();
      assert.ok(request,path);
      assert.equal(newTarget,ctx.Intl.Collator,path);
      assert.equal(args.length,path===defaults?1:2,path);
      assert.equal(args[0],request.lang,path);
      const gets=[];
      if (path!==defaults) {
        const obj=args[1];
        assert.equal(Object.getPrototypeOf(obj),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(obj),[field],path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(obj,field),descriptor(request.input),path);
        args[1]=new Proxy(obj,{get(o,key,self) {
          gets.push(key);
          return Reflect.get(o,key,self);
        }});
      }
      const value=Reflect.construct(fn,args,newTarget);
      if (path!==defaults) {
        assert.deepEqual(gets,["usage","localeMatcher","collation","numeric",
          "caseFirst","sensitivity","ignorePunctuation"],path);
      }
      assert.equal(Object.getPrototypeOf(value),proto,path);
      assert.ok(!instances.has(value),path);
      instances.add(value);
      state={value,...request,phase:"resolve",index:0};
      return value;
    }});
    hook(proto,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(state.phase,"resolve",path);
      assert.equal(self,state.value,path);
      assert.equal(args.length,0,path);
      const result=Reflect.apply(fn,self,args);
      const b=result[field];
      assert.equal(typeof b,"boolean",path);
      assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(result,field),descriptor(b),path);
      assert.ok(!outputs.has(result),path);
      outputs.add(result);
      if (state.input!==undefined) assert.equal(b,state.input,path);
      if (path===defaults) assert.equal(b,state.fallback,path);
      state.flag=b;
      state.phase=path===compare?"get":"assert";
      return result;
    }});
    Object.defineProperty(proto,"compare",{...getter,get:new Proxy(getter.get,{
      apply(fn,self,args) {
        assert.equal(state.phase,"get",path);
        assert.equal(self,state.value,path);
        assert.equal(args.length,0,path);
        const bound=Reflect.apply(fn,self,args);
        state.phase="compare";
        if (state.index===0) {
          state.native=bound;
          state.callback=new Proxy(bound,{apply(target,receiver,args) {
            assert.equal(state.phase,"compare",path);
            assert.equal(receiver,state.value,path);
            assert.equal(target,state.native,path);
            const [mark]=marks[state.index];
            assert.deepEqual(Array.from(args),["",mark],path);
            const result=Reflect.apply(target,receiver,args);
            assert.equal(result,state.flag?0:-1,path);
            state.phase="assert";
            return result;
          }});
        }
        assert.equal(state.native,bound,path);
        return state.callback;
      }
    })});
    undo.unshift(()=>Object.defineProperty(proto,"compare",getter));
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(state.phase,"assert",path);
      assert.equal(self,ctx.assert,path);
      const value=path===compare?(state.flag?0:-1):state.flag;
      const expected=[value,value];
      if (path===defaults) expected.push(state.title+" default ignorePunctuation to "+value);
      if (path===compare) expected.push("Compare to "+marks[state.index][1]);
      assert.deepEqual(Array.from(args),expected,path);
      const output=Reflect.apply(fn,self,args);
      done++;
      if (path===compare&&++state.index<marks.length) state.phase="get";
      else state=undefined;
      return output;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3200}),undefined,path);
    assert.deepEqual(actions,[],path);
    assert.equal(state,undefined,path);
    assert.equal(done,wanted,path);
    return done;
  } finally {
    for (const restore of undo) restore();
  }
}
