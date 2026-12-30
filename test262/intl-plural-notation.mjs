import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const [compact,options]=[
  ["test/intl402/PluralRules/compactDisplay-undefined-unless-notation-compact.js","cffa2faa04b9a5e154876a56cbbf91b0233d974bcfa3cb0c2d8648bebf9277bc"],
  ["test/intl402/PluralRules/notation.js","d8d510c7180f01db6fd9c578dff55167d32e8dfc216467f20ba23fa06177b1bf"]
];
const pins=new Map([compact,options]);
export const intlPluralNotationSite=path=>pins.has(path);
export const intlPluralNotationCount=path=>path===compact[0]?30:path===options[0]?17:0;

export function intlPluralNotationMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlPluralNotation",path);
  assert.ok(pins.has(path),path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const legal=["standard","compact","scientific","engineering"];
const invalid=["COMPACT","ståndard",123,false,null,{},[],""];
const reads=["localeMatcher","type","notation","compactDisplay",
  "minimumIntegerDigits","minimumFractionDigits","maximumFractionDigits",
  "minimumSignificantDigits","maximumSignificantDigits","roundingIncrement",
  "roundingMode","roundingPriority","trailingZeroDisplay"];

export function preflightIntlPluralNotation(ctx,path) {
  assert.ok(pins.has(path),path);
  for(const notation of legal) {
    const options=new ctx.Intl.PluralRules("en",{notation,compactDisplay:"long"}).resolvedOptions();
    assert.equal(options.notation,notation,path);
    assert.equal("compactDisplay" in options,notation==="compact",path);
    if(notation==="compact") assert.equal(options.compactDisplay,"long",path);
  }
  return intlPluralNotationCount(path);
}

function compactCalls() {
  const calls=[];
  for(const compactDisplay of ["long","short"]) {
    calls.push({
      fields:{notation:"compact",compactDisplay},
      labels:["notation (compact, "+compactDisplay+")","compactDisplay (compact, "+compactDisplay+")"]
    },{
      fields:{compactDisplay},
      labels:["notation (standard is the default)",
        "compactDisplay not defined for standard notation (undefined, "+compactDisplay+")"]
    });
  }
  for(const notation of ["standard","scientific","engineering"]) {
    for(const compactDisplay of ["long","short",undefined]) {
      const tail=" ("+notation+", "+compactDisplay+")";
      calls.push({fields:{notation,compactDisplay},
        labels:["notation"+tail,"compactDisplay not defined"+tail]});
    }
  }
  calls.push({fields:{notation:"compact"},labels:["notation (compact, undefined)",
    "compactDisplay (short is the default)"]},
    {labels:["notation (standard is the default)","compactDisplay not defined for standard notation"]});
  return calls;
}

function optionCalls() {
  return [false,true].flatMap(boxed=>legal.map(notation=>({
    fields:{notation},boxed,locale:"en",labels:["Resolved options should have notation "+notation]
  }))).concat(invalid.map(notation=>({
    fields:{notation},locale:"en",error:"RangeError",labels:["Exception should be thrown for "+notation]
  })),[{fields:{notation:Symbol("foo")},locale:"en",error:"TypeError",
    labels:["Exception should be thrown for symbol"]}]);
}

function checkValue(ctx,value,want,boxed,path) {
  if(boxed) {
    assert.equal(Object.getPrototypeOf(value),ctx.String.prototype,path);
    assert.equal(String.prototype.valueOf.call(value),want,path);
  } else if(typeof want==="symbol") {
    assert.equal(typeof value,"symbol",path);
    assert.equal(value.description,"foo",path);
    assert.equal(Symbol.keyFor(value),undefined,path);
  } else if(want && typeof want==="object") {
    const array=Array.isArray(want);
    assert.equal(Object.getPrototypeOf(value),array?ctx.Array.prototype:ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(value),array?["length"]:[],path);
    if(array) assert.equal(value.length,0,path);
  } else assert.equal(value,want,path);
}

export function traceIntlPluralNotation(ctx,script,path) {
  const total=preflightIntlPluralNotation(ctx,path);
  const display=path===compact[0],cases=display?compactCalls():optionCalls();
  const base=ctx.Intl.PluralRules.prototype, undo=[];
  const hook=(o,key,h)=>hookNumberUnit(undo,o,key,h,path);
  const boxes=[],made=new Set(),resolved=new Set(),errors=new Set();
  let stage="start",i=0,receiver,checks=[],view=[],calls=0;
  try {
    if(!display) hook(ctx,"String",{construct(fn,args,target) {
      assert.ok(cases[i]?.boxed,path);
      assert.equal(target,ctx.String,path);
      assert.deepEqual(Array.from(args),[cases[i].fields.notation],path);
      const box=Reflect.construct(fn,args,fn);
      boxes.push(box);
      return box;
    }});
    hook(ctx.Intl,"PluralRules",{construct(fn,args,target) {
      const item=cases[i];
      assert.ok(item,path);
      assert.equal(stage,item.error?"callback":"start",path);
      assert.equal(target,ctx.Intl.PluralRules,path);
      assert.equal(args.length,item.fields?2:0,path);
      assert.equal(args[0],item.locale,path);
      const supplied=[],copy=Array.from(args);
      if(item.fields) {
        const bag=args[1];
        assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(bag),Object.keys(item.fields),path);
        for(const [key,value] of Object.entries(item.fields)) {
          const d=Object.getOwnPropertyDescriptor(bag,key);
          assert.ok(d?.writable&&d.enumerable&&d.configurable,path);
          checkValue(ctx,d.value,value,item.boxed,path);
          if(item.boxed) assert.equal(d.value,boxes.at(-1),path);
        }
        copy[1]=new Proxy(bag,{get(obj,key,recv) {
          supplied.push(key);
          return Reflect.get(obj,key,recv);
        }});
      }
      try {
        receiver=Reflect.construct(fn,copy,fn);
      } catch(error) {
        assert.ok(item.error,path);
        assert.equal(error.constructor,ctx[item.error],path);
        assert.deepEqual(supplied,reads.slice(0,3),path);
        errors.add(error);
        stage="rejected";
        throw error;
      }
      assert.ok(!item.error,path);
      assert.equal(Object.getPrototypeOf(receiver),base,path);
      if(item.fields) assert.deepEqual(supplied,reads,path);
      made.add(receiver);
      stage="resolved";
      return receiver;
    }});
    hook(base,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(stage,"resolved",path);
      assert.equal(self,receiver,path);
      assert.equal(args.length,0,path);
      const result=Reflect.apply(fn,self,args);
      resolved.add(result);
      assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
      const item=cases[i], label=item.fields?.notation??"standard",short=label==="compact";
      const compactDisplay=item.fields?.compactDisplay??"short";
      assert.equal(result.notation,label,path);
      assert.equal("compactDisplay" in result,short,path);
      assert.equal(Object.hasOwn(result,"compactDisplay"),short,path);
      if(short) assert.equal(result.compactDisplay,compactDisplay,path);
      checks=display?[[label,label,item.labels[0]],short?
        [compactDisplay,compactDisplay,item.labels[1]]:[true,item.labels[1]]]:[[true,item.labels[0]]];
      view=display?[["get","notation"],[short?"get":"has","compactDisplay"]]:[["get","notation"]];
      stage="assert";
      return new Proxy(result,{
        get(obj,key,recv) {
          assert.deepEqual(view.shift(),["get",key],path);
          return Reflect.get(obj,key,recv);
        },
        has(obj,key) {
          assert.deepEqual(view.shift(),["has",key],path);
          return Reflect.has(obj,key);
        }
      });
    }});
    const confirm=kind=>({apply(fn,self,args) {
      assert.equal(stage,"assert",path);
      assert.equal(kind==="sameValue",checks[0]?.length===3,path);
      assert.deepEqual(Array.from(args),checks.shift(),path);
      assert.equal(view.length,checks.length,path);
      const result=Reflect.apply(fn,self,args);
      calls++;
      if(!checks.length) {stage="start";i++;}
      return result;
    }});
    hook(ctx,"assert",confirm("assert"));
    hook(ctx.assert,"sameValue",confirm("sameValue"));
    if(!display) hook(ctx.assert,"throws",{apply(fn,self,args) {
      assert.equal(stage,"start",path);
      const item=cases[i];
      assert.ok(item?.error,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx[item.error],path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(args[2],item.labels[0],path);
      stage="callback";
      const result=Reflect.apply(fn,self,args);
      assert.equal(stage,"rejected",path);
      stage="start"; i++; calls++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:2400}),undefined,path);
    assert.equal(stage,"start",path);
    assert.equal(i,cases.length,path);
    assert.equal(made.size,display?15:8,path);
    assert.equal(resolved.size,made.size,path);
    assert.equal(errors.size,display?0:9,path);
    assert.equal(new Set(boxes).size,display?0:4,path);
    assert.equal(boxes.length,display?0:4,path);
    assert.equal(calls,total,path);
    return calls;
  } finally {
    for(const restore of undo) restore();
  }
}
