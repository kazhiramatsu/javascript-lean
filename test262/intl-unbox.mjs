import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const pins=new Map([
  ["test/intl402/BigInt/prototype/toLocaleString/this-value-invalid.js","22a592cdad4176ad84635a252b4279d3c1a1c67f726378f80ebefa951890b238"],
  ["test/intl402/Number/prototype/toLocaleString/this-number-value.js","8368e0346c2a7d57d5e336b580fe88a61207214f6189f28a9a61c8cfc9586381"],
  ["test/intl402/String/prototype/localeCompare/return-abrupt-this-value.js","af60083f915b090d6a239c4724d21263cdeb8ad470d3484502198012db48da23"]
]);
const owner=path=>path.split("/")[2];
const invalid={
  Number:[undefined,null,"5",false,"method"],
  String:[undefined,null],
  BigInt:[undefined,null,false,"5","symbol",5,-1234567.89,NaN,-Infinity,"method","bigMethod"]
};
const valid=[5,NaN,-1234567.89,-Infinity];
const message={
  BigInt:"BigInt.prototype.toLocaleString did not throw with this = ",
  Number:"Number.prototype.toLocaleString did not reject this = ",
  String:"String.prototype.localeCompare did not reject this = "
};
const stringify=(family,value)=>value==="symbol"?"Symbol()":
  value==="method"||value==="bigMethod"?(family==="BigInt"?"[object Object]":"5"):String(value);
export const intlUnboxSite=path=>pins.has(path);
export const intlUnboxCount=path=>invalid[owner(path)].length+(owner(path)==="Number"?valid.length:0);
export function intlUnboxMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlUnbox",path);
  assert.ok(pins.has(path),path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],owner(path)==="BigInt"?["BigInt"]:[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function preflightIntlUnbox(ctx,path) {
  assert.ok(pins.has(path),path);
  if(owner(path)==="Number") {
    const locale=new ctx.Intl.NumberFormat().resolvedOptions().locale;
    assert.match(locale,/^[a-z]{2,3}(?:-[A-Z][a-z]{3})?(?:-[A-Z]{2}|-[0-9]{3})?$/,path);
  }
  return intlUnboxCount(path);
}

// Delay access to the object literals until the first throws assertion.
// This leaves the realm's global arrays, iterators and forEach unchanged.
export function traceIntlUnbox(ctx,script,path) {
  const target=preflightIntlUnbox(ctx,path);
  const family=owner(path),method=family==="String"?"localeCompare":"toLocaleString";
  const Constructor=ctx[family],rows=invalid[family],big=family==="BigInt";
  const undo=[],fresh=new Set(),events=[],answers=[];
  const hook=(obj,key,h)=>hookNumberUnit(undo,obj,key,h,path);
  let n=0,positive=0,converted=0,throwing=false,checking=false,failures=0,boxes=0,boxed;
  function requireRow(i,arg) {
    const expected=rows[i];
    assert.ok(i<rows.length,path);
    assert.ok(Object.is(ctx.invalidValues[i],arg),path);
    if(expected==="method"||expected==="bigMethod") {
      assert.equal(Object.getPrototypeOf(arg),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(arg),["valueOf"],path);
    } else if(expected==="symbol") {
      assert.equal(typeof arg,"symbol",path);
      assert.equal(arg.description,undefined,path);
      assert.equal(ctx.Symbol.keyFor(arg),undefined,path);
    } else assert.ok(Object.is(arg,expected),path+" receiver "+i);
  }
  function hooks() {
    const items=ctx.invalidValues;
    assert.ok(Array.isArray(items)&&items.length===rows.length,path);
    for(let i=0;i<items.length;i++) {
      const row=rows[i],value=items[i];
      requireRow(i,value);
      if(row!=="method"&&row!=="bigMethod") continue;
      assert.ok(!fresh.has(value),path);
      fresh.add(value);
      hook(value,"valueOf",{apply(fn,self,args) {
        assert.equal(self,value,path);
        assert.equal(n,i,path);
        assert.equal(throwing,false,path);
        assert.equal(family,"Number",path);
        assert.equal(args.length,0,path);
        events.push("valueOf:"+n);
        const v=Reflect.apply(fn,self,args);
        assert.equal(v,5,path);
        return v;
      }});
    }
    if(family==="Number") assert.deepEqual(Array.from(ctx.validValues),valid,path);
  }
  try {
    if(big) {
      hook(ctx.Object.prototype,"toString",{apply(fn,self,args) {
        if(!fresh.has(self)) return Reflect.apply(fn,self,args);
        assert.ok(checking&&!throwing,path);
        assert.equal(self,ctx.invalidValues[n],path);
        assert.equal(args.length,0,path);
        events.push("toString:"+n);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,"[object Object]",path);
        return result;
      }});
      hook(ctx,"String",{apply(fn,self,args) {
        assert.ok(!throwing&&!checking,path);
        assert.equal(n,converted,path);
        assert.equal(args.length,1,path);
        requireRow(n,args[0]);
        checking=true;
        let out;
        try {out=Reflect.apply(fn,self,args);}
        finally {checking=false;}
        assert.equal(out,stringify(family,rows[n]),path);
        converted++;
        return out;
      }});
    } else if(family==="Number") {
      hook(ctx,"Number",{construct(fn,args,newTarget) {
        assert.equal(newTarget,ctx.Number,path);
        assert.equal(n,rows.length,path);
        assert.equal(positive,boxes++,path);
        assert.equal(boxed,undefined,path);
        assert.equal(answers.length,1,path);
        assert.equal(args.length,1,path);
        assert.ok(Object.is(args[0],valid[positive]),path);
        boxed=Reflect.construct(fn,args,newTarget);
        assert.ok(!fresh.has(boxed),path);
        fresh.add(boxed);
        assert.equal(Object.getPrototypeOf(boxed),Constructor.prototype,path);
        const stored=Reflect.apply(Constructor.prototype.valueOf,boxed,[]);
        assert.ok(Object.is(stored,valid[positive]),path);
        return boxed;
      }});
      hook(ctx.assert,"sameValue",{apply(fn,self,args){
        assert.equal(self,ctx.assert,path);
        assert.equal(n,rows.length,path);
        assert.equal(answers.length,2,path);
        const text="Number.prototype.toLocaleString produces different results for Number value "+
          String(valid[positive])+" and corresponding Number object.";
        assert.deepEqual(Array.from(args),[answers[0],answers[1],text],path);
        answers.length=0;
        boxed=undefined;
        positive++;
        return Reflect.apply(fn,self,args);
      }});
    }
    hook(ctx.assert,"throws",{apply(fn,self,args){
      if(n===0) hooks();
      assert.ok(!throwing&&n<rows.length,path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],ctx.TypeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(args[2],message[family]+stringify(family,rows[n])+".",path);
      assert.equal(converted,big?n+1:0,path);
      const seen=events.length;
      throwing=true;
      try {
        const out=Reflect.apply(fn,self,args);
        assert.equal(failures,n+1,path);
        assert.equal(events.length,seen,path);
        n++;
        return out;
      } finally {throwing=false;}
    }});
    hook(Constructor.prototype,method,{apply(fn,self,args) {
      if(throwing) {
        assert.equal(n,failures,path);
        requireRow(n,self);
        assert.deepEqual(Array.from(args),family==="String"?[""]:[],path);
        try {Reflect.apply(fn,self,args);}
        catch(error) {
          assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
          failures++;
          throw error;
        }
        assert.fail("invalid receiver returned normally: "+path);
      }
      assert.ok(family==="Number"&&n===rows.length&&positive<valid.length,path);
      assert.equal(args.length,0,path);
      if(answers.length===0) assert.ok(Object.is(self,valid[positive]),path);
      else assert.ok(answers.length===1&&boxed&&self===boxed,path);
      const text=Reflect.apply(fn,self,args);
      assert.equal(typeof text,"string",path);
      answers.push(text);
      return text;
    }});
    assert.equal(script.runInContext(ctx,{timeout:2500}),undefined,path);
    assert.equal(n,rows.length,path);
    assert.equal(boxes,positive,path);
    assert.equal(n+positive,target,path);
    assert.equal(answers.length,0,path);
    assert.deepEqual(events,big?["toString:9","toString:10"]:
      family==="Number"?["valueOf:4"]:[],path);
    return n+positive;
  } finally {
    for(const restore of undo) restore();
  }
}
