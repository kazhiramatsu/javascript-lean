import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/Collator/prototype/compare/non-normative-sensitivity.js","dfeeb1f4caedbfcfc438b8141305bf2cf6b90956a39e96af4704e41fbb5f4d73"]
]);
export const intlCollatorFilterSite=path=>paths.has(path);
export function intlCollatorFilterProfile(path) {
  if (paths.has(path)) return "intlCollatorFilter";
}
export function intlCollatorFilterMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlCollatorFilterProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["compareArray.js"],["assert.js","sta.js","compareArray.js"],
      ["sloppy","strict"]],path);
}

const languages=["de","en","es","it"];
const modes=["base","accent","case","variant"];
const inputs=[[65,97],[98,65],[69],[98],[97,65],[102,67],[225,193],[65,227]]
  .map(row=>String.fromCharCode(...row));
const target=inputs[0];
function key(mode,x) {
  // Independent finite counterpart of the case/mark feature projection.
  const normalized=x.normalize("NFD");
  const letters=mode==="base"||mode==="case"?normalized.replace(/[\u0301\u0303]/g,""):normalized;
  return mode==="base"||mode==="accent"?letters.toLowerCase():letters;
}
const accepted=(mode,x)=>key(mode,x)===key(mode,target);
const options=sensitivity=>({usage:"search",sensitivity,localeMatcher:"lookup"});

export function preflightIntlCollatorFilter(ctx,path) {
  assert.ok(paths.has(path),path);
  const C=ctx.Intl.Collator;
  assert.deepEqual(Array.from(C.supportedLocalesOf(languages,{localeMatcher:"lookup"})),languages,path);
  let count=0;
  for (const lang of languages) for (const mode of modes) {
    const compare=new C([lang],options(mode)).compare;
    for (const x of inputs) {
      const score=compare(x,target);
      assert.equal(typeof score,"number",path);
      assert.equal(Number.isNaN(score),false,path);
      assert.equal(score===0,accepted(mode,x),path+" "+lang+" "+mode+" "+x);
      count++;
    }
  }
  assert.equal(count,128,path);
  return languages.length*modes.length;
}

export function traceIntlCollatorFilter(ctx,script,path) {
  assert.ok(paths.has(path),path);
  const C=ctx.Intl.Collator, proto=C.prototype, undo=[];
  const getter=Object.getOwnPropertyDescriptor(proto,"compare");
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const resultSets=new Set(), instances=new Set(), expectedTables=new Set();
  let expected, round, lang=0, level=0, phase="supported", checked=0, visited=0;
  function step(before,after) {
    assert.equal(phase,before,path);
    phase=after;
  }
  try {
    hook(C,"supportedLocalesOf",{apply(fn,self,args) {
      step("supported","names");
      assert.equal(self,ctx.Intl.Collator,path);
      assert.equal(args.length,2,path);
      assert.deepEqual(Array.from(args[0]),languages,path);
      assert.deepEqual({...args[1]},{localeMatcher:"lookup"},path);
      const result=Reflect.apply(fn,self,args);
      assert.deepEqual(Array.from(result),languages,path);
      return result;
    }});
    hook(ctx.Object,"getOwnPropertyNames",{apply(fn,self,args) {
      step("names","construct");
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      expected=args[0];
      assert.equal(Object.getPrototypeOf(expected),ctx.Object.prototype,path);
      assert.ok(!expectedTables.has(expected),path);
      expectedTables.add(expected);
      assert.deepEqual(Reflect.ownKeys(expected),modes,path);
      const names=Reflect.apply(fn,self,args);
      assert.deepEqual(Array.from(names),modes,path);
      for (const name of names) {
        const xs=expected[name];
        assert.equal(Object.getPrototypeOf(xs),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(xs),inputs.filter(x=>accepted(name,x)),path);
        assert.ok(!resultSets.has(xs),path);
        resultSets.add(xs);
      }
      return names;
    }});
    hook(ctx.Intl,"Collator",{construct(fn,args,newTarget) {
      step("construct","getter");
      const mode=modes[level];
      assert.equal(newTarget,ctx.Intl.Collator,path);
      assert.equal(args.length,2,path);
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(args[0]),[languages[lang]],path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual({...args[1]},options(mode),path);
      const value=Reflect.construct(fn,args,newTarget);
      assert.equal(Object.getPrototypeOf(value),proto,path);
      assert.ok(!instances.has(value),path);
      instances.add(value);
      round={value,mode,k:0,out:[]};
      return value;
    }});
    Object.defineProperty(proto,"compare",{...getter,get:new Proxy(getter.get,{
      apply(fn,self,args) {
        step("getter","invoke");
        assert.equal(self,round.value,path);
        assert.equal(args.length,0,path);
        const bound=Reflect.apply(fn,self,args);
        if (round.k===0) {
          round.bound=bound;
          round.observer=new Proxy(bound,{apply(targetFn,receiver,actual) {
            assert.equal(targetFn,round.bound,path);
            assert.equal(receiver,round.value,path);
            const word=inputs[round.k++];
            assert.deepEqual(Array.from(actual),[word,target],path);
            const score=Reflect.apply(targetFn,receiver,actual);
            assert.equal(typeof score,"number",path);
            assert.equal(Number.isNaN(score),false,path);
            assert.equal(score===0,accepted(round.mode,word),path);
            if (score===0) round.out.push(word);
            step("invoke",round.k<inputs.length?"getter":"assert");
            visited++;
            return score;
          }});
        }
        assert.equal(bound,round.bound,path);
        return round.observer;
      }
    })});
    undo.unshift(()=>Object.defineProperty(proto,"compare",getter));
    hook(ctx.assert,"compareArray",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(round.k,inputs.length,path);
      const [matches,reference]=args;
      assert.equal(reference,expected[modes[level]],path);
      assert.equal(Object.getPrototypeOf(matches),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(matches),round.out,path);
      assert.ok(!resultSets.has(matches),path);
      resultSets.add(matches);
      const result=Reflect.apply(fn,self,args);
      checked++;
      if (++level===modes.length) {
        level=0;
        lang++;
        step("assert",lang<languages.length?"names":"done");
      } else step("assert","construct");
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3400}),undefined,path);
    assert.equal(phase,"done",path);
    assert.equal(checked,16,path);
    assert.equal(visited,128,path);
    return checked;
  } finally {
    for (const restore of undo) restore();
  }
}
