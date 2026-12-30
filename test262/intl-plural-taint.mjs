import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const pins=new Map([
  ["test/intl402/PluralRules/prototype/select/tainting.js","6441eade59cb5caef6f7274822489bc26a7bacea98c6df5aea19349ac42ce20f"]
]);
const keys=["type","__type","_type","type_","type__"];
const labels=["zero","one","two","few","many","other"];
export const intlPluralTaintSite=path=>pins.has(path);

export function intlPluralTaintMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlPluralTaint",path);
  assert.ok(pins.has(path),path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["testIntl.js"],["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

export function traceIntlPluralTaint(ctx,script,path) {
  assert.ok(pins.has(path),path);
  const undo=[],proto=ctx.Object.prototype,base=ctx.Intl.PluralRules.prototype;
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const setters=new Map(),calls=[];
  let stage="begin",instance,result;
  try {
    hook(ctx,"taintProperties",{apply(fn,self,args) {
      assert.equal(stage,"begin",path);
      assert.equal(args.length,1,path);
      assert.deepEqual(Array.from(args[0]),["type"],path);
      stage="taint";
      const value=Reflect.apply(fn,self,args);
      assert.equal(setters.size,keys.length,path);
      assert.equal(value,undefined,path);
      stage="create";
      return value;
    }});
    hook(ctx.Object,"defineProperty",{apply(fn,self,args) {
      const [o,k,d]=args;
      if(o!==proto) return Reflect.apply(fn,self,args);
      assert.equal(stage,"taint",path);
      assert.equal(k,keys[setters.size],path);
      assert.equal(Object.hasOwn(o,k),false,path);
      assert.deepEqual(Reflect.ownKeys(d),["set","enumerable","configurable"],path);
      assert.equal(d.set.length,1,path);
      const setter=new Proxy(d.set,{apply(target,receiver,values) {
        calls.push([k,receiver,values[0]]);
        return Reflect.apply(target,receiver,values);
      }});
      setters.set(k,setter);
      d.set=setter;
      const output=Reflect.apply(fn,self,args);
      assert.equal(output,proto,path);
      return output;
    }});
    hook(ctx.Intl,"PluralRules",{construct(fn,args,target) {
      assert.equal(stage,"create",path);
      assert.equal(args.length,0,path);
      assert.equal(target,ctx.Intl.PluralRules,path);
      instance=Reflect.construct(fn,args,fn);
      assert.equal(Object.getPrototypeOf(instance),base,path);
      stage="select";
      return instance;
    }});
    hook(base,"select",{apply(fn,self,args) {
      assert.equal(stage,"select",path);
      assert.equal(self,instance,path);
      assert.deepEqual(Array.from(args),[9],path);
      result=Reflect.apply(fn,self,args);
      assert.ok(labels.includes(result),path);
      stage="done";
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:2100}),undefined,path);
    assert.equal(stage,"done",path);
    assert.equal(ctx.pr,instance,path);
    assert.equal(ctx.time,result,path);
    assert.equal(calls.length,0,path);
    for(const [key,setter] of setters) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(proto,key),
        {get:undefined,set:setter,enumerable:false,configurable:true},path);
      assert.equal(Object.hasOwn(instance,key),false,path);
      // These are controls after the original assertions, never Script calls.
      assert.throws(()=>Reflect.set(instance,key,"cardinal",instance),error=>
        error instanceof ctx.Test262Error &&
        error.message==="Client code can adversely affect behavior: setter for "+key+".",path);
      assert.equal(Object.hasOwn(instance,key),false,path);
    }
    assert.equal(calls.length,keys.length,path);
    calls.forEach(([key,self,value],i)=>{
      assert.equal(key,keys[i],path);
      assert.equal(self,instance,path);
      assert.equal(value,"cardinal",path);
    });
    return calls.length;
  } finally {
    for(const restore of undo) restore();
  }
}
