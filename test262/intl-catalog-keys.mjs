import assert from "node:assert/strict";

const controls=new Map([
  ["test/intl402/Intl/supportedValuesOf/coerced-to-string.js",["bbcefad7e8e38254f14d6f3ea048ae9e78cf159de8eeeab237fdf93f05259c86",true]],
  ["test/intl402/Intl/supportedValuesOf/invalid-key.js",["a8b1dccf0d29308e978d8f5fa2837f89c1d5d3a75297966f84aeabc7e8cff18f",false]]
]);

export function catalogKeysMetadata(row,profile) {
  const {path}=row;
  assert.ok(controls.has(path),path);
  const [digest,positive]=controls.get(path);
  const includes=positive?["compareArray.js"]:[];
  assert.equal(profile,positive?"intlCatalogKeysCompare":"intlCatalogKeys",path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl-enumeration"],includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

const record=Symbol("record"), array=Symbol("array");
const argumentsExpected=["","hourCycle","locale","language","script","region",
  "calendars","collations","currencies","numberingSystems","timeZones","units",
  "CALENDAR","Collation","Currency","numberingsystem","timezone","UNIT","calendar\0",
  undefined,null,false,true,NaN,0,Math.PI,123n,record,array];

function label(arg) {
  if(arg===record) return "[object Object]";
  if(arg===array) return "";
  return String(arg);
}

// A second fresh realm with the exact harness installed. Track the two
// conversions of record and array separately, even though their text
// agrees. A trap or observer error must not pass an assert.throws call.
export function traceIntlCatalogKeys(ctx,script,path) {
  assert.ok(controls.has(path),path);
  const positive=controls.get(path)[1];
  const expected=positive?ctx.TypeError:ctx.RangeError;
  const undo=[], errors=new Set(), successes=[], conversions=[];
  let index=0, thunk=false, customCalls=0, compares=0;
  const seen=new Map();
  function patch(object,field,apply) {
    const d=Object.getOwnPropertyDescriptor(object,field);
    assert.equal(typeof d.value,"function",path);
    Object.defineProperty(object,field,{...d,value:new Proxy(d.value,{apply})});
    undo.unshift(()=>Object.defineProperty(object,field,d));
  }
  function effect(object,field,name) {
    patch(object,field,(f,r,a)=>{
      const goal=argumentsExpected[index];
      if(!positive && (goal===record || goal===array) && r &&
          Object.getPrototypeOf(r)===(goal===record?ctx.Object:ctx.Array).prototype) {
        assert.equal(a.length,0,path);
        if(!seen.has(goal)) seen.set(goal,r);
        assert.equal(seen.get(goal),r,path);
        conversions.push((thunk?"key":"message")+"."+name);
      }
      return Reflect.apply(f,r,a);
    });
  }
  function wrapped(fn,self,args) {
    const value=args[0];
    if(index===0) assert.equal(value,"calendar",path);
    if(index===1) {
      assert.equal(Object.getPrototypeOf(value),ctx.String.prototype,path);
      assert.equal(ctx.String.prototype.valueOf.call(value),"calendar",path);
    }
    if(index===2) {
      assert.equal(Object.getPrototypeOf(value),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(value),["toString"],path);
      patch(value,"toString",(f,r,a)=>{
        assert.equal(r,value,path);
        assert.equal(a.length,0,path);
        const key=Reflect.apply(f,r,a);
        assert.equal(key,"calendar",path);
        customCalls++;
        return key;
      });
    }
    const result=Reflect.apply(fn,self,args);
    assert.ok(Array.isArray(result) && !successes.includes(result),path);
    assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
    if(index>0) assert.deepEqual(Array.from(result),Array.from(successes[0]),path);
    successes.push(result);
    index++;
    return result;
  }
  try {
    patch(ctx.assert,"throws",(fn,self,args)=>{
      assert.equal(args.length,positive?2:3,path);
      assert.equal(args[0],expected,path);
      assert.equal(typeof args[1],"function",path);
      assert.ok(!thunk,path);
      if(positive) assert.equal(index,3,path);
      else assert.equal(args[2],"key: "+label(argumentsExpected[index]),path);
      const before=errors.size;
      thunk=true;
      const r=Reflect.apply(fn,self,args);
      thunk=false;
      assert.equal(errors.size,before+1,path);
      return r;
    });
    if(positive) patch(ctx.assert,"compareArray",(fn,self,args)=>{
      assert.equal(args.length,2,path);
      assert.equal(args[0],successes[1+compares],path);
      assert.equal(args[1],successes[0],path);
      compares++;
      return Reflect.apply(fn,self,args);
    });
    if(!positive) {
      effect(ctx.Object.prototype,"valueOf","valueOf");
      effect(ctx.Object.prototype,"toString","tag");
      effect(ctx.Array.prototype,"toString","array");
      effect(ctx.Array.prototype,"join","join");
    }
    patch(ctx.Intl,"supportedValuesOf",(fn,self,args)=>{
      assert.equal(self,ctx.Intl,path);
      assert.equal(args.length,1,path);
      if(positive && index<3) {
        assert.ok(!thunk,path);
        return wrapped(fn,self,args);
      }
      assert.ok(thunk,path);
      if(positive) assert.equal(typeof args[0],"symbol",path);
      else {
        const goal=argumentsExpected[index];
        if(goal===record||goal===array) assert.equal(args[0],seen.get(goal),path);
        else assert.ok(Object.is(args[0],goal),path+" at "+index);
      }
      let thrown;
      try { Reflect.apply(fn,self,args); } catch(e) { thrown=e; }
      assert.ok(thrown && !errors.has(thrown),path);
      assert.equal(Object.getPrototypeOf(thrown),expected.prototype,path);
      errors.add(thrown);
      index++;
      throw thrown;
    });
    assert.equal(script.runInContext(ctx,{timeout:2400}),undefined,path);
    assert.equal(index,positive?4:argumentsExpected.length,path);
    assert.equal(successes.length,positive?3:0,path);
    assert.equal(compares,positive?2:0,path);
    assert.equal(errors.size,positive?1:argumentsExpected.length,path);
    assert.equal(customCalls,positive?1:0,path);
    assert.deepEqual(conversions,positive?[]:[
      "message.valueOf","message.tag","key.tag",
      "message.valueOf","message.array","message.join","key.array","key.join"
    ],path);
    return {calls:index,normal:successes.length,errors:errors.size};
  } finally {
    for (const reset of undo) reset();
  }
}
