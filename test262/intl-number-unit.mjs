import assert from "node:assert/strict";
import { Script } from "node:vm";

const paths=new Map([
  ["test/intl402/NumberFormat/constructor-order.js","419586c7faf1cd8f262979c445061cc8dc123efeea1ec02e00f8b2f8ab626122"],
  ["test/intl402/NumberFormat/currency-code-invalid.js","c3cc9d270dca3147f8c3ee2e0b2d45036cbee6dc47023148f522289ab4217db2"],
  ["test/intl402/NumberFormat/currency-code-well-formed.js","e484adceea6519cb76393bc0b7cb7cf8033b6615d99729b55b8b589ba5c0f1e4"],
  ["test/intl402/NumberFormat/prototype/format/units-invalid.js","7397fa67533eeba5ebc2eedf05b1d68e0492cc3988caf7e4bc83caf4bec96c5a"]
]);

export const intlNumberUnitSite=path=>paths.has(path);
export function intlNumberUnitMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.equal(profile,"intlNumberUnit",path);
  const features=path.includes("/currency-code-")?[]:["Intl.NumberFormat-unified"];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function hookNumberUnit(undo,object,key,hooks,path) {
  const d=Object.getOwnPropertyDescriptor(object,key);
  assert.equal(typeof d?.value,"function",path);
  Object.defineProperty(object,key,{...d,value:new Proxy(d.value,hooks)});
  undo.unshift(()=>Object.defineProperty(object,key,d));
}

const order=["localeMatcher","numberingSystem","style","currency","currencyDisplay",
  "currencySign","unit","unitDisplay"];
export function unitOptions(ctx,path,bag,record,stop) {
  assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(bag),Object.keys(record),path);
  for(const [k,value] of Object.entries(record))
    assert.deepEqual(Object.getOwnPropertyDescriptor(bag,k),
      {value,writable:true,enumerable:true,configurable:true},path);
  const got=[];
  const options=new Proxy(bag,{
    get(o,k,r) { got.push(k); return Reflect.get(o,k,r); }
  });
  const check=()=>{
    if(stop) assert.deepEqual(got,order.slice(0,order.indexOf(stop)+1),path);
    else {
      assert.deepEqual(got.slice(0,order.length),order,path);
      assert.ok(got.slice(order.length).every(key=>!order.includes(key)),path);
    }
  };
  return {options,check};
}

export function traceIntlNumberUnit(ctx,script,path) {
  assert.ok(paths.has(path),path);
  const conflict=path.endsWith("/constructor-order.js");
  const currency=path.includes("/currency-code-");
  const success=path.endsWith("/currency-code-well-formed.js");
  const count=currency?(success?5:9):conflict?2:93;
  const values=[],errors=new Set(),undo=[],seen=new Set();
  const C=ctx.Intl.NumberFormat;
  let open, code, instance, phase=success?"start":"failure";
  const patch=(obj,k,hooks)=>hookNumberUnit(undo,obj,k,hooks,path);
  try {
    patch(ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(phase,"failure",path);
        assert.equal(args.length,conflict?2:3,path);
        assert.equal(args[0],conflict&&!values.length?ctx.TypeError:ctx.RangeError,path);
        assert.equal(typeof args[1],"function",path);
        open=args[0];
        phase="start";
        const v=Reflect.apply(fn,self,args);
        assert.equal(phase,"caught",path);
        if(!conflict)
          assert.equal(args[2],currency?"Invalid currency code '"+code+"' was not rejected.":"Throw for "+code,path);
        phase="failure";
        return v;
      }
    });
    patch(ctx.Intl,"NumberFormat",{
      construct(fn,args,target) {
        assert.equal(phase,"start",path);
        assert.equal(target,ctx.Intl.NumberFormat,path);
        assert.equal(args.length,2,path);
        assert.ok(values.length<count,path);
        if(currency||conflict) {
          assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
          assert.deepEqual(Array.from(args[0]),currency?["de-de"]:[],path);
        } else assert.equal(args[0],undefined,path);
        const bag=args[1];
        code=currency?bag.currency:conflict?"test":bag.unit;
        assert.equal(typeof code,"string",path);
        const props=currency?{style:"currency",currency:code}:
          !conflict?{style:"unit",unit:code}:values.length?
            {style:"unit",currency:code}:{style:"currency",unit:code};
        const stop=success?null:conflict||currency?"currency":"unit";
        const {options,check}=unitOptions(ctx,path,bag,props,stop);
        values.push(code);
        try {
          instance=Reflect.construct(fn,[args[0],options],target);
        } catch(error) {
          check();
          assert.ok(!success,path);
          assert.equal(Object.getPrototypeOf(error),open.prototype,path);
          assert.equal(error.constructor,open,path);
          assert.ok(!errors.has(error),path);
          errors.add(error);
          phase="caught";
          throw error;
        }
        check();
        assert.ok(success,path);
        assert.equal(Object.getPrototypeOf(instance),fn.prototype,path);
        assert.ok(!seen.has(instance),path);
        seen.add(instance);
        phase="resolve";
        return instance;
      }
    });
    patch(C.prototype,"resolvedOptions",{
      apply(fn,self,args) {
        assert.equal(phase,"resolve",path);
        assert.equal(self,instance,path);
        assert.equal(args.length,0,path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out.style,"currency",path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(out,"currency"),
          {value:code.toUpperCase(),writable:true,enumerable:true,configurable:true},path);
        assert.ok(!("unit" in out),path);
        phase="upper";
        return out;
      }
    });
    if(success) patch(ctx.String.prototype,"toUpperCase",{
      apply(fn,self,args) {
        assert.equal(phase,"upper",path);
        assert.equal(self,code,path);
        assert.equal(args.length,0,path);
        const value=Reflect.apply(fn,self,args);
        assert.equal(value,code.toUpperCase(),path);
        phase="check";
        return value;
      }
    });
    patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"check",path);
        assert.deepEqual(Array.from(args),[code.toUpperCase(),code.toUpperCase(),
          "Currency "+code+" was not correctly accepted."],path);
        const v=Reflect.apply(fn,self,args);
        phase="start";
        return v;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:2300}),undefined,path);
    assert.equal(phase,success?"start":"failure",path);
    assert.equal(values.length,count,path);
    assert.equal(errors.size,success?0:count,path);
    if(!conflict) {
      const array=currency?(success?ctx.wellFormedCurrencyCodes:ctx.invalidCurrencyCodes):
        new Script("units").runInContext(ctx,{timeout:600});
      assert.equal(Object.getPrototypeOf(array),ctx.Array.prototype,path);
      assert.deepEqual(values,Array.from(array),path);
    }
    return values.length;
  } finally {
    for(const restore of undo) restore();
  }
}
