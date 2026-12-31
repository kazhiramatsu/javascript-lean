import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/constructor-options-roundingMode-invalid.js","21744473a981e901b10fcf7b2ad9166bc07ed5b33b6e1d6642d6f843856def46"]
]);
export const intlModeAbruptSite=path=>paths.has(path);
export const intlModeAbruptProfile=path=>paths.has(path)?"intlModeAbrupt":undefined;
export function intlModeAbruptMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,"intlModeAbrupt",path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-v3"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const gets=["localeMatcher","numberingSystem","style","currency","currencyDisplay",
  "currencySign","unit","unitDisplay","notation","minimumIntegerDigits","minimumFractionDigits",
  "maximumFractionDigits","minimumSignificantDigits","maximumSignificantDigits","roundingIncrement",
  "roundingMode"];
const messages=["null","number","boolean","invalid string","Symbol","broken `toString` implementation"];
const values=[null,3,true,"HalfExpand"];
export function preflightIntlModeAbrupt(ctx,path) {
  assert.ok(paths.has(path),path);
  assert.equal(typeof ctx.Intl.NumberFormat,"function",path);
  assert.equal(typeof ctx.Test262Error,"function",path);
  return messages.length;
}

export function traceIntlModeAbrupt(ctx,script,path) {
  const count=preflightIntlModeAbrupt(ctx,path);
  const undo=[],errors=new Set(),options=new Set();
  let step=0,invocations=0,out,interned;
  const kinds=[...values.map(()=>ctx.RangeError),ctx.TypeError,ctx.Test262Error];
  try {
    hookNumberUnit(undo,ctx,"Symbol",{apply(fn,self,args) {
      assert.equal(step,4,path);
      assert.equal(interned,undefined,path);
      assert.deepEqual(Array.from(args),["halfExpand"],path);
      interned=Reflect.apply(fn,self,args);
      assert.equal(typeof interned,"symbol",path);
      assert.equal(Symbol.keyFor(interned),undefined,path);
      return interned;
    }},path);
    hookNumberUnit(undo,ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.NumberFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],"en",path);
      assert.equal(invocations++,step,path);
      const bag=args[1];
      assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(bag),["roundingMode"],path);
      options.add(bag);
      const value=bag.roundingMode;
      assert.equal(value,step<4?values[step]:step===4?interned:ctx.brokenToString,path);
      if(step===4) assert.equal(interned,ctx.symbol,path);

      const order=[];
      let proxy,raised;
      if(step===5) {
        assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(value),["toString"],path);
        const method=value.toString;
        assert.equal(typeof method,"function",path);
        proxy=new Proxy(value,{get(o,k,r) {
          order.push(k);
          if(k!=="toString") return Reflect.get(o,k,r);
          return new Proxy(method,{apply(target,thisArg,argv) {
            assert.equal(thisArg,proxy,path);
            assert.equal(argv.length,0,path);
            order.push("call");
            try { return Reflect.apply(target,thisArg,argv); }
            catch(error) {
              assert.equal(error.constructor,ctx.Test262Error,path);
              assert.equal(error.message,"",path);
              raised=error;
              throw error;
            }
          }});
        }});
      }
      const wrapped=new Proxy(bag,{get(o,k,r) {
        order.push(k);
        return proxy && k==="roundingMode"?proxy:Reflect.get(o,k,r);
      }});
      try { Reflect.construct(fn,[args[0],wrapped],target); }
      catch(error) {
        assert.deepEqual(order,step===5?[...gets,ctx.Symbol.toPrimitive,"toString","call"]:gets,path);
        assert.equal(error.constructor,kinds[step],path);
        if(step===5) assert.equal(error,raised,path);
        assert.ok(!errors.has(error),path);
        errors.add(error);
        out=error;
        throw error;
      }
      assert.fail(path+" constructor completed normally");
    }},path);
    hookNumberUnit(undo,ctx.assert,"throws",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],kinds[step],path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(args[2],messages[step],path);
      out=undefined;
      const result=Reflect.apply(fn,self,args);
      assert.equal(out.constructor,kinds[step++],path);
      return result;
    }},path);
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(step,count,path);
    assert.equal(errors.size,count,path);
    assert.equal(options.size,count,path);
    assert.equal(invocations,count,path);
    return step;
  } finally {
    for(const restore of undo) restore();
  }
}
