import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { hookNumberUnit } from "./intl-number-unit.mjs";
import { intlLocaleLookupProfile, intlLocaleLookupMetadata, preflightIntlLocaleLookup } from "./intl-locale-lookup.mjs";

export const intlLocaleLookupResolveSite = path => intlLocaleLookupProfile(path) === "intlLocaleLookupResolve";
export { intlLocaleLookupMetadata as intlLocaleLookupResolveMetadata };

export const intlLocaleLookupResolveMessage =
  'with locale "zh" Expected SameValue(«"default"», «"pinyin"») to be true';

const tags = ["en","ar","bn","de","es","fi","ja","kn","ko","ln","si","sv","vi","zh"];

function fails(ctx,script,path,origin) {
  assert.throws(() => script.runInContext(ctx,{timeout:2400}), e =>
    Object.getPrototypeOf(e) === ctx.Test262Error.prototype &&
    e.message === intlLocaleLookupResolveMessage && (!origin || e === origin()),path);
}

// Measure all source-language data without invoking any comparison callback.
// No missing language or supportedLocalesOf skip can mask the disagreement.
function prepare(ctx,path) {
  const total = preflightIntlLocaleLookup(ctx,path);
  const rows = tags.map(tag => Array.from(new ctx.Intl.Locale(tag).getCollations()));
  assert.equal(rows.reduce((n,row) => n+row.length,0),total,path);
  rows.forEach(row => {
    assert.ok(row.length>0,path);
    assert.equal(new Set(row).size,row.length,path);
  });
  const stop = rows.at(-1).indexOf("pinyin");
  assert.ok(stop>=0,path);
  const preceding = total - rows.at(-1).length + stop;
  assert.ok(preceding>=tags.length-1,path);
  return {rows,preceding};
}

function traced(ctx,script,path) {
  const {rows,preceding}=prepare(ctx,path);
  const undo=[],seen=new Set();
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const locProto=ctx.Intl.Locale.prototype,coProto=ctx.Intl.Collator.prototype;
  let i=0,j=0,phase="supported",loc,co,thrown,successes=0;
  const phaseIs=x=>assert.equal(phase,x,path+" "+tags[i]+" "+j);
  const fresh=v=>{
    assert.ok(!seen.has(v),path);
    seen.add(v);
    return v;
  };
  function dense(v,want) {
    assert.ok(Array.isArray(v),path);
    assert.equal(Object.getPrototypeOf(v),ctx.Array.prototype,path);
    fresh(v);
    assert.deepEqual(Reflect.ownKeys(v),[...want.keys()].map(String).concat("length"),path);
    for (const [k,x] of want.entries()) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(v,String(k)),
        {value:x,writable:true,enumerable:true,configurable:true},path);
    }
    assert.deepEqual(Array.from(v),want,path);
  }
  const conflict=()=>tags[i]==="zh" && rows[i][j]==="pinyin";
  const expected=()=>conflict()?"default":rows[i][j];
  try {
    hook(ctx.Intl.Collator,"supportedLocalesOf",{apply(fn,self,args) {
      phaseIs("supported");
      assert.ok(i<tags.length,path);
      assert.equal(self,ctx.Intl.Collator,path);
      assert.deepEqual(Array.from(args),[tags[i]],path);
      const xs=Reflect.apply(fn,self,args);
      dense(xs,[tags[i]]);
      phase="locale";
      return xs;
    }});
    hook(ctx.Intl,"Locale",{construct(fn,args) {
      phaseIs("locale");
      assert.deepEqual(Array.from(args),[tags[i]],path);
      loc=fresh(Reflect.construct(fn,args));
      assert.equal(Object.getPrototypeOf(loc),locProto,path);
      phase="collations";
      return loc;
    }});
    hook(locProto,"getCollations",{apply(fn,self,args) {
      phaseIs("collations");
      assert.equal(self,loc,path);
      assert.equal(args.length,0,path);
      const xs=Reflect.apply(fn,self,args);
      dense(xs,rows[i]);
      phase="construct";
      return xs;
    }});
    hook(ctx.Intl,"Collator",{construct(fn,args) {
      phaseIs("construct");
      assert.equal(args.length,2,path);
      assert.equal(args[0],tags[i],path);
      assert.equal(Object.getPrototypeOf(fresh(args[1])),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[1]),["collation"],path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(args[1],"collation"),
        {value:rows[i][j],writable:true,enumerable:true,configurable:true},path);
      co=fresh(Reflect.construct(fn,args));
      assert.equal(Object.getPrototypeOf(co),coProto,path);
      phase="resolve";
      return co;
    }});
    hook(coProto,"resolvedOptions",{apply(fn,self,args) {
      phaseIs("resolve");
      assert.equal(self,co,path);
      assert.equal(args.length,0,path);
      const result=fresh(Reflect.apply(fn,self,args));
      assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
      // The implementation may echo the explicit option as a Unicode extension.
      // The Script compares the separate collation property below.
      assert.ok(result.locale === tags[i] || result.locale === tags[i]+"-u-co-"+rows[i][j],path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(result,"collation"),
        {value:expected(),writable:true,enumerable:true,configurable:true},path);
      phase="assert";
      return result;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      phaseIs("assert");
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[expected(),rows[i][j],'with locale "'+tags[i]+'"'],path);
      if (conflict()) {
        assert.equal(successes,preceding,path);
        assert.equal(i,tags.length-1,path);
        try { return Reflect.apply(fn,self,args); }
        catch (e) { phase="failed"; thrown=e; throw e; }
      }
      const result=Reflect.apply(fn,self,args);
      successes++;
      if (++j === rows[i].length) {
        j=0;
        i++;
        phase="supported";
      } else phase="construct";
      return result;
    }});
    fails(ctx,script,path,()=>thrown);
    phaseIs("failed");
    assert.equal(successes,preceding,path);
    return successes;
  } finally {
    for (const restore of undo) restore();
  }
}

export function observeIntlLocaleLookupResolve(row,source,harness,mode) {
  const {path}=row;
  intlLocaleLookupMetadata(row,"intlLocaleLookupResolve");
  assert.equal(sha256(source),row.sha256,path);
  assert.ok(row.modes.includes(mode),path);
  const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
  function fresh() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const file of row.harness)
      new Script(harness.get(file),{filename:"harness/"+file}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  fails(fresh(),script,path);
  return traced(fresh(),script,path);
}
