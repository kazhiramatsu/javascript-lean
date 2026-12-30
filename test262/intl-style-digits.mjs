import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/currency-digits-nonstandard-notation.js","8904faef2e8a003b84b8192074f27ac5090d115c2a59e4143137fa6ea479a8f9"],
  ["test/intl402/NumberFormat/currency-digits.js","26aa06890a9bfcb4e987ae8bb3a5713761b87a95bf55060e9f9f3cd401ad478b"]
]);
export const intlStyleDigitsSite=path=>paths.has(path);
export const intlStyleDigitsProfile=path=>paths.has(path)?"intlStyleDigits":undefined;
export function intlStyleDigitsMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,"intlStyleDigits",path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const gets=["localeMatcher","numberingSystem","style","currency","currencyDisplay",
  "currencySign","unit","unitDisplay","notation","minimumIntegerDigits","minimumFractionDigits",
  "maximumFractionDigits","minimumSignificantDigits","maximumSignificantDigits","roundingIncrement",
  "roundingMode","roundingPriority","trailingZeroDisplay","compactDisplay","useGrouping","signDisplay"];
const low="minimumFractionDigits",high="maximumFractionDigits";
const maxMessage="Currency data not used; maximumFractionDigits should match minimumFractionDigits";

function schedule(path) {
  assert.ok(paths.has(path),path);
  if(path.endsWith("/currency-digits.js")) return [{currency:"USD"}];
  return ["compact","engineering","scientific"].flatMap(notation=>
    ["JPY","KWD","USD"].map(currency=>({currency,notation})));
}

export function preflightIntlStyleDigits(ctx,path) {
  assert.equal(typeof ctx.Intl.NumberFormat,"function",path);
  return schedule(path).reduce((total,row)=>total+(row.notation?2:1),0);
}

export function traceIntlStyleDigits(ctx,script,path) {
  const rows=schedule(path),undo=[],allocated=new Set();
  const proto=ctx.Intl.NumberFormat.prototype;
  const expected=preflightIntlStyleDigits(ctx,path);
  let index=0,reported=0,receiver,reads=[],want=[],records=0;
  function start(args,construct,run) {
    const row=rows[index];
    assert.ok(row,path);
    assert.equal(receiver,undefined,path);
    assert.equal(construct,!!row.notation,path);
    assert.equal(args.length,2,path);
    if(construct) assert.equal(args[0],"en-US",path);
    else {
      assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[0]),["length"],path);
      assert.equal(args[0].length,0,path);
    }
    const bag={style:"currency",...row};
    assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(args[1]),Object.keys(bag),path);
    for(const [k,value] of Object.entries(bag))
      assert.deepEqual(Object.getOwnPropertyDescriptor(args[1],k),
        {value,writable:true,enumerable:true,configurable:true},path);
    const order=[];
    const options=new Proxy(args[1],{get(o,k,r) {
      order.push(k);
      return Reflect.get(o,k,r);
    }});
    receiver=run([args[0],options]);
    assert.deepEqual(order,gets,path);
    assert.equal(Object.getPrototypeOf(receiver),proto,path);
    assert.ok(!allocated.has(receiver),path);
    allocated.add(receiver);
    records=0;
    return receiver;
  }
  try {
    hookNumberUnit(undo,ctx.Intl,"NumberFormat",{
      construct(fn,args,target) {
        assert.equal(target,ctx.Intl.NumberFormat,path);
        return start(args,true,a=>Reflect.construct(fn,a,target));
      },
      apply(fn,self,args) {
        assert.equal(self,ctx.Intl,path);
        return start(args,false,a=>Reflect.apply(fn,self,a));
      }
    },path);
    hookNumberUnit(undo,proto,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(self,receiver,path);
      assert.equal(args.length,0,path);
      assert.equal(want.length,0,path);
      const options=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(options),ctx.Object.prototype,path);
      assert.ok(!allocated.has(options),path);
      allocated.add(options);
      const {currency,notation}=rows[index];
      assert.equal(options.currency,currency,path);
      assert.equal(options.style,"currency",path);
      assert.equal(options.notation,notation??"standard",path);
      const min=options[low],max=options[high];
      if(notation) {
        assert.equal(records,0,path);
        assert.equal(min,0,path);
        assert.equal(max,notation==="compact"?0:3,path);
        want=[low,high];
      } else {
        assert.ok(records<2,path);
        assert.ok(Number.isInteger(min)&&min>=0,path);
        assert.equal(min,max,path);
        want=[records===0?high:low];
      }
      records++;
      return new Proxy(options,{get(o,k,r) {
        assert.equal(k,want.shift(),path);
        const v=Reflect.get(o,k,r);
        reads.push([k,v]);
        return v;
      }});
    }},path);
    hookNumberUnit(undo,ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(want.length,0,path);
      const {currency,notation}=rows[index];
      assert.equal(records,notation?1:2,path);
      if(notation) {
        const [key,v]=reads.shift();
        assert.deepEqual(Array.from(args),[v,v,
          "Didn't get correct "+key+" for "+currency+" in "+notation+" notation."],path);
      } else {
        const [[,max],[,min]]=reads;
        assert.equal(reads.length,2,path);
        assert.deepEqual(Array.from(args),[min,max,maxMessage],path);
        reads=[];
      }
      const out=Reflect.apply(fn,self,args);
      if(!reads.length) { receiver=undefined; index++; }
      reported++;
      return out;
    }},path);
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(index,rows.length,path);
    assert.equal(reported,expected,path);
    return reported;
  } finally {
    for(const restore of undo) restore();
  }
}
