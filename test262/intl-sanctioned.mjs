import assert from "node:assert/strict";
import {Script} from "node:vm";
import {hookNumberUnit,unitOptions} from "./intl-number-unit.mjs";

const paths=new Map([
    ["test/intl402/NumberFormat/constructor-unit.js","ab494393694953d2b95d314738eb8c0f4da6d8f8bd5d9e4ae7b6f5514abd96f9"]
]);
export const intlSanctionedSite=path=>paths.has(path);
export function intlSanctionedMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.equal(profile,"intlSanctioned",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-unified"],["testIntl.js"],
      ["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

export const simpleUnits=Object.freeze(("acre bit byte celsius centimeter day degree "+
  "fahrenheit fluid-ounce foot gallon gigabit gigabyte gram hectare hour inch kilobit "+
  "kilobyte kilogram kilometer liter megabit megabyte meter microsecond mile mile-scandinavian "+
  "milliliter millimeter millisecond minute month nanosecond ounce percent petabyte pound "+
  "second stone terabit terabyte week yard year").split(" "));

export const sanctionedVisits=Object.freeze(simpleUnits.flatMap(x=>[
  x,...simpleUnits.flatMap(y=>[x+"-per-"+y,y+"-per-"+x])
]));

export function helperTrace(undo,ctx,path,before) {
  let list;
  hookNumberUnit(undo,ctx,"allSimpleSanctionedUnits",{
    apply(fn,self,args) {
      assert.equal(list,undefined,path);
      assert.equal(args.length,0,path);
      before();
      list=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(list),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(list),simpleUnits,path);
      return list;
    }
  },path);
  return ()=>{
    assert.ok(list,path);
    assert.equal(new Script("units").runInContext(ctx,{timeout:500}),list,path);
    assert.deepEqual(Array.from(list),simpleUnits,path);
  };
}

function failures(ctx) {
  const out=[[{style:"unit"},ctx.TypeError,"unit"]];
  for(const unit of ["test","MILE","kB"]) {
    for(const style of [undefined,"decimal","unit"])
      out.push([{style,unit},ctx.RangeError,"unit"]);
    out.push([{style:"currency",unit},ctx.TypeError,"currency"]);
    out.push([{style:"currency",unit,currency:"USD"},ctx.RangeError,"unit"]);
  }
  return out;
}

function field(obj,k,v,path) {
  assert.deepEqual(Object.getOwnPropertyDescriptor(obj,k),
    {value:v,writable:true,enumerable:true,configurable:true},path);
}

export function traceIntlSanctioned(ctx,script,path) {
  assert.ok(paths.has(path),path);
  const fail=failures(ctx);
  const undo=[], seen=new Set(), C=ctx.Intl.NumberFormat;
  let phase="throws", count=0, current, record, step;
  const patch=(obj,key,hooks)=>hookNumberUnit(undo,obj,key,hooks,path);
  try {
    const finish=helperTrace(undo,ctx,path,()=>{
      assert.equal(phase,"helper",path);
      assert.equal(count,17,path);
      phase="unit";
    });
    patch(ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(phase,"throws",path);
        const [bag,error]=fail[count];
        assert.equal(args.length,count?3:2,path);
        assert.equal(args[0],error,path);
        assert.equal(typeof args[1],"function",path);
        if(count)
          assert.equal(args[2],"{ style: "+bag.style+", unit: "+bag.unit+" }",path);
        phase="reject";
        const value=Reflect.apply(fn,self,args);
        assert.equal(phase,"caught",path);
        phase=count===fail.length?"percent":"throws";
        return value;
      }
    });
    patch(ctx.Intl,"NumberFormat",{
      construct(fn,args,target) {
        assert.equal(target,ctx.Intl.NumberFormat,path);
        assert.equal(args.length,2,path);
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(args[0]),[],path);
        const [bag,error,stop]=count<fail.length?fail[count]:
          [count===fail.length?{style:"percent"}:{style:"unit",unit:sanctionedVisits[count-17]}];
        assert.equal(phase,error?"reject":bag.style,path);
        const {options,check}=unitOptions(ctx,path,args[1],bag,stop);
        count++;
        try {
          current=Reflect.construct(fn,[args[0],options],target);
        } catch(e) {
          check();
          assert.ok(error,path);
          assert.equal(Object.getPrototypeOf(e),error.prototype,path);
          assert.equal(e.constructor,error,path);
          assert.ok(!seen.has(e),path);
          seen.add(e);
          phase="caught";
          throw e;
        }
        check();
        assert.equal(error,undefined,path);
        assert.equal(Object.getPrototypeOf(current),fn.prototype,path);
        assert.ok(!seen.has(current),path);
        seen.add(current);
        record=bag;
        step=0;
        phase="resolve";
        return current;
      }
    });
    patch(C.prototype,"resolvedOptions",{
      apply(fn,self,args) {
        assert.equal(phase,"resolve",path);
        assert.equal(self,current,path);
        assert.equal(args.length,0,path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
        assert.ok(!seen.has(result),path);
        seen.add(result);
        field(result,"style",record.style,path);
        if(record.style==="percent") {
          assert.ok(!("unit" in result),path);
          assert.equal(result.unit,undefined,path);
        } else field(result,"unit",record.unit,path);
        phase="assert";
        return result;
      }
    });
    patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"assert",path);
        const pct=record.style==="percent";
        const expected=pct?["percent",false,undefined][step]:step?record.unit:"unit";
        assert.deepEqual(Array.from(args),[expected,expected],path);
        const result=Reflect.apply(fn,self,args);
        step++;
        if(pct) phase=step===3?"helper":"resolve";
        else phase=step===2?"unit":"assert";
        return result;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:8500}),undefined,path);
    finish();
    assert.equal(phase,"unit",path);
    assert.equal(count,4112,path);
    assert.equal(seen.size,4112+4095+3,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
