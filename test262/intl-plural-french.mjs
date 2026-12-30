import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const pins=new Map([
  ["test/intl402/PluralRules/prototype/select/notation.js","f4cf034c4af5d48ed19992643b08333e3e8fb9c3660245542e032d5ec0f11d92"]
]);
export const intlPluralFrenchSite=path=>pins.has(path);

export function intlPluralFrenchMetadata(row,profile) {
  const {path}=row;
  assert.ok(pins.has(path),path);
  assert.equal(profile,"intlPluralFrench",path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const forms=["standard","compact"];
const reads=["localeMatcher","type","notation","compactDisplay",
  "minimumIntegerDigits","minimumFractionDigits","maximumFractionDigits",
  "minimumSignificantDigits","maximumSignificantDigits","roundingIncrement",
  "roundingMode","roundingPriority","trailingZeroDisplay"];
const probes=[[2e6,"many","many"],[2.5e6,"other","many"],[3e-6,"one","one"]];
const inputs=[[1e6,"many","many"],[1.5e6,"other","many"],[1e-6,"one","one"]];

export function preflightIntlPluralFrench(ctx,path) {
  assert.ok(pins.has(path),path);
  const PR=ctx.Intl.PluralRules;
  assert.deepEqual(Array.from(PR.supportedLocalesOf(["fr"])),["fr"],path);
  for(const [i,notation] of forms.entries()) {
    const pr=new PR("fr",{notation}),ro=pr.resolvedOptions();
    assert.equal(ro.locale,"fr",path);
    assert.equal(ro.type,"cardinal",path);
    assert.equal(ro.notation,notation,path);
    assert.equal(ro.compactDisplay,i?"short":undefined,path);
    assert.equal(ro.roundingMode,"halfExpand",path);
    assert.equal(ro.roundingPriority,i?"morePrecision":"auto",path);
    assert.equal(ro.minimumIntegerDigits,1,path);
    // The pinned runtime omits both fraction fields for compact notation.
    // The Script observes select(), whose six results are checked below.
    for (const [key,n] of [["minimumFractionDigits",0],["maximumFractionDigits",3]]) {
      assert.equal(Object.hasOwn(ro,key),!i,path);
      assert.equal(ro[key],i ? undefined : n,path);
    }
    assert.equal(ro.minimumSignificantDigits,i?1:undefined,path);
    assert.equal(ro.maximumSignificantDigits,i?2:undefined,path);
    for(const cell of probes) assert.equal(pr.select(cell[0]),cell[i+1],path+" "+notation+" "+cell[0]);
  }
  return 6;
}

export function traceIntlPluralFrench(ctx,script,path) {
  const count=preflightIntlPluralFrench(ctx,path);
  const undo=[],instances=[],proto=ctx.Intl.PluralRules.prototype;
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let step=0,stage="create",observed;
  try {
    hook(ctx.Intl,"PluralRules",{construct(fn,args) {
      assert.equal(stage,"create",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"fr",path);
      const notation=forms[instances.length],options=args[1],fields=[];
      assert.equal(Object.getPrototypeOf(options),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(options),["notation"],path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(options,"notation"),
        {value:notation,writable:true,enumerable:true,configurable:true},path);
      const view=new Proxy(options,{get(o,k,r) {fields.push(k);return Reflect.get(o,k,r);}});
      const created=Reflect.construct(fn,["fr",view]);
      assert.deepEqual(fields,reads,path);
      assert.equal(Object.getPrototypeOf(created),proto,path);
      assert.equal(instances.includes(created),false,path);
      instances.push(created);
      if(instances.length===2) stage="select";
      return created;
    }});
    hook(proto,"select",{apply(fn,self,args) {
      assert.equal(stage,"select",path);
      const i=step%2,expected=inputs[Math.floor(step/2)];
      assert.equal(self,instances[i],path);
      assert.deepEqual(Array.from(args),[expected[0]],path);
      assert.deepEqual([ctx.value,ctx.standard,ctx.compact],expected,path);
      observed=Reflect.apply(fn,self,args);
      assert.equal(observed,expected[i+1],path);
      stage="assert";
      return observed;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(stage,"assert",path);
      assert.equal(self,ctx.assert,path);
      const i=step%2,expected=inputs[Math.floor(step/2)];
      assert.deepEqual(Array.from(args),[observed,expected[i+1],forms[i]+" notation: "+expected[0]],path);
      const result=Reflect.apply(fn,self,args);
      stage=++step===count?"done":"select";
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:2100}),undefined,path);
    assert.equal(stage,"done",path);
    assert.equal(instances.length,2,path);
    assert.equal(ctx.prstandard,instances[0],path);
    assert.equal(ctx.prcompact,instances[1],path);
    assert.deepEqual(Array.from(ctx.values,o=>[o.value,o.standard,o.compact]),inputs,path);
    return step;
  } finally {
    for(const restore of undo) restore();
  }
}
