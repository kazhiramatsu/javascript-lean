import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {watchDurationBag} from "./intl-duration-reject.mjs";

const files=new Map([
  ["test/intl402/DurationFormat/prototype/format/taint-temporal-duration-prototype.js","c99060e8b554f738511d1de3bcfed4917eeaa2831747349e2faa639e2e0a93de"],
  ["test/intl402/DurationFormat/prototype/format/temporal-duration-object-arg.js","e2ba70719241cd232349ae3e1126989fb1eab09a404e8a2117bf4158dc4acc20"],
  ["test/intl402/DurationFormat/prototype/format/temporal-duration-string-arg.js","b16b66a2f3fd93b181ec4b901605b8a4c9e6db007290dc3f40467b9c5f9831a8"],
  ["test/intl402/DurationFormat/prototype/formatToParts/taint-temporal-duration-prototype.js","d10a01f94589c7cd2c714e7367c38583dc599fedd01fbc2fdea2d4b78ab98659"],
  ["test/intl402/DurationFormat/prototype/formatToParts/temporal-duration-object-arg.js","9eeb7c4386bd3831692ddb3fe1030fc5a8e230c7c6a61f07e323b0273403995e"],
  ["test/intl402/DurationFormat/prototype/formatToParts/temporal-duration-string-arg.js","a7c8e5c389912676265413ca1afddf7ac66aabbb73e1c8e9765e2a30fbed649d"]
]);

const tainted=path=>path.endsWith("/taint-temporal-duration-prototype.js");
const text=path=>path.endsWith("/temporal-duration-string-arg.js");
const parts=path=>path.includes("/formatToParts/");
export const intlDurationTemporalSite=path=>files.has(path);
export const intlDurationTemporalCount=path=>tainted(path)?1:2;
export function intlDurationTemporalMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,parts(path)?"intlDurationTemporalParts":"intlDurationTemporal",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal","Intl.DurationFormat"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const units=["years","months","weeks","days","hours","minutes","seconds",
  "milliseconds","microseconds","nanoseconds"];
const values=units.map((_,i)=>i+1);
const record=Object.fromEntries(units.map((u,i)=>[u,values[i]]));
const inputs=[{years:0},record];
const iso=["PT0S","P1Y2M3W4DT5H6M7.00800901S"];
const field=value=>({value,writable:true,enumerable:true,configurable:true});
const validLabel=/^[a-z]{2,3}(?:-[A-Z][a-z]{3})?(?:-(?:[A-Z]{2}|[0-9]{3}))?$/;

function configured(ctx,df,path) {
  const r=df.resolvedOptions();
  assert.match(r.locale,validLabel,path);
  assert.match(r.numberingSystem,/^[a-z0-9]{3,8}$/,path);
  assert.equal(r.style,"short",path);
  for(const k of units) {
    assert.equal(r[k],"short",path+" "+k);
    assert.equal(r[k+"Display"],"auto",path+" "+k+"Display");
  }
  assert.equal(Object.hasOwn(r,"fractionalDigits"),false,path);
  return r;
}

export function preflightIntlDurationTemporal(ctx,path) {
  assert.ok(files.has(path),path);
  const TD=ctx.Temporal.Duration;
  assert.equal(typeof TD,"function",path);
  assert.equal(Symbol.toPrimitive in TD.prototype,false,path);
  assert.equal("unit" in ctx.Object.prototype,false,path);
  for(const k of units) {
    const d=Object.getOwnPropertyDescriptor(TD.prototype,k);
    assert.equal(typeof d?.get,"function",path);
    assert.deepEqual(d,{get:d.get,set:undefined,enumerable:false,configurable:true},path);
  }
  const r=configured(ctx,new ctx.Intl.DurationFormat(),path);
  if(parts(path)&&!tainted(path)) {
    for(const key of ["type","value","unit"]) assert.equal(key in ctx.String.prototype,false,path);
  }
  if(parts(path)&&tainted(path)) {
    // Capacity.Sized applies only to the emitted number calls. The zero
    // record has no active fields. The full record emits all ten in order.
    for(const [i,k] of units.entries()) {
      const options={numberingSystem:r.numberingSystem,style:"unit",unit:k.slice(0,-1),unitDisplay:"short"};
      if(i>0) options.signDisplay="never";
      const size=new ctx.Intl.NumberFormat(r.locale,options).formatToParts(values[i]).length;
      assert.ok(size>=1 && size<=65536,path);
    }
  }
  return true;
}

function observeOutput(ctx,out,asParts,claim,path) {
  if(!asParts) {
    assert.equal(typeof out,"string",path);
    return out;
  }
  assert.ok(Array.isArray(out)&&out.length<=13107200,path);
  claim(out,ctx.Array.prototype);
  assert.deepEqual(Object.getOwnPropertyDescriptor(out,"length"),
    {value:out.length,writable:true,enumerable:false,configurable:false},path);
  assert.deepEqual(Reflect.ownKeys(out),Array.from(out.keys(),String).concat("length"),path);
  return Array.from(out,(entry,i)=>{
    claim(entry,ctx.Object.prototype);
    assert.deepEqual(Object.getOwnPropertyDescriptor(out,String(i)),field(entry),path);
    const keys=Object.hasOwn(entry,"unit")?["type","value","unit"]:["type","value"];
    assert.deepEqual(Reflect.ownKeys(entry),keys,path);
    for(const k of keys) {
      assert.equal(typeof entry[k],"string",path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(entry,k),field(entry[k]),path);
    }
    if(keys.length===2) assert.equal(entry.unit,undefined,path);
    return [entry.type,entry.value,entry.unit];
  });
}

// Run after the uninstrumented Script in a different initialized realm.
// Getter and descriptor-hook checks can fail even when both outputs happen to be equal.
export function traceIntlDurationTemporal(ctx,script,path) {
  assert.ok(files.has(path),path);
  const TD=ctx.Temporal.Duration, DF=ctx.Intl.DurationFormat, proto=TD.prototype;
  const poison=tainted(path), string=text(path), compare=parts(path);
  // Loop variants use the character helper with two strings. Only
  // the prototype mutation variant in this directory requests arrays.
  const arrays=compare&&poison,chars=compare&&!poison;
  if(chars) for(const key of ["type","value","unit"]) assert.equal(key in ctx.String.prototype,false,path);
  const method=arrays?"formatToParts":"format",n=poison?1:2;
  const undo=[],seen=new Set(),objects=[],bags=[],prior=new Map(),changed=new Set();
  const hook=(o,k,traps)=>hookNumberUnit(undo,o,k,traps,path);
  const claim=(x,p)=>{
    assert.equal(Object.getPrototypeOf(x),p,path);
    assert.ok(!seen.has(x),path);
    seen.add(x);
  };
  let phase=string?"formatter":"duration",round=0,rewrites=0,checks=0;
  let df,expected,actual,observed,left,label,descriptor,index;
  let assertTotal=0;
  try {
    for(const k of units) {
      const d=Object.getOwnPropertyDescriptor(proto,k);
      assert.equal(typeof d?.get,"function",path);
      const proxy=new Proxy(d.get,{apply(){assert.fail(path+" read Temporal duration getter "+k);}});
      const tracked={...d,get:proxy};
      Object.defineProperty(proto,k,tracked);
      prior.set(k,tracked);
      undo.unshift(()=>Object.defineProperty(proto,k,d));
    }
    hook(ctx.Temporal,"Duration",{
      construct(fn,args,target) {
        assert.equal(phase,"duration",path);
        assert.equal(target,ctx.Temporal.Duration,path);
        assert.deepEqual(Array.from(args),!poison&&objects.length===0?[]:values,path);
        const obj=Reflect.construct(fn,args,target);
        claim(obj,proto);
        assert.deepEqual(Reflect.ownKeys(obj),[],path);
        objects.push(obj);
        if(objects.length===n) phase="formatter";
        return obj;
      }
    });
    hook(ctx.Intl,"DurationFormat",{
      construct(fn,args,target) {
        assert.equal(phase,"formatter",path);
        assert.equal(target,ctx.Intl.DurationFormat,path);
        assert.equal(args.length,0,path);
        df=Reflect.construct(fn,args,target);
        claim(df,DF.prototype);
        configured(ctx,df,path);
        phase="expected";
        return df;
      }
    });
    hook(DF.prototype,method,{
      apply(fn,self,args) {
        assert.equal(self,df,path);
        assert.equal(args.length,1,path);
        if(phase==="expected") {
          if(poison) {
            assert.equal(args[0],objects[0],path);
            expected=Reflect.apply(fn,self,args);
          } else {
            claim(args[0],ctx.Object.prototype);
            bags.push(args[0]);
            const watched=watchDurationBag(ctx,path,args[0],inputs[round]);
            expected=Reflect.apply(fn,self,[watched.proxy]);
            watched.readThrough();
          }
          observed=observeOutput(ctx,expected,arrays,claim,path);
          phase=poison?"descriptor":"actual";
          return expected;
        }
        assert.equal(phase,"actual",path);
        assert.equal(args[0],string?iso[round]:objects[round],path);
        actual=Reflect.apply(fn,self,args);
        const other=observeOutput(ctx,actual,arrays,claim,path);
        assert.deepEqual(other,observed,path);
        index=0;
        if(arrays) {
          assert.notEqual(actual,expected,path);
          left=[actual.length,...other.flat()];
          assert.equal(left.length,1+3*actual.length,path);
        } else if(chars) {
          assert.equal(actual.length,expected.length,path);
          assert.ok(actual.length<=0xFFFFFFFF,path);
          left=[actual.length];
          for(let i=0;i<actual.length;++i) {
            for(const key of ["type","value","unit"]) {
              assert.equal(Reflect.get(ctx.Object(actual[i]),key,actual[i]),undefined,path);
              assert.equal(Reflect.get(ctx.Object(expected[i]),key,expected[i]),undefined,path);
              left.push(undefined);
            }
          }
          assert.equal(left.length,1+3*actual.length,path);
        } else left=[actual];
        assertTotal+=left.length;
        label=poison?undefined:'"'+iso[round]+'"';
        phase=compare||poison||string?"assert":"interpolate";
        return actual;
      }
    });
    hook(proto,"toString",{
      apply(fn,self,args) {
        assert.equal(phase,"interpolate",path);
        assert.equal(self,objects[round],path);
        assert.equal(args.length,0,path);
        const s=Reflect.apply(fn,self,args);
        assert.equal(s,iso[round],path);
        phase="assert";
        return s;
      }
    });
    if(poison) {
      hook(ctx.Object,"getOwnPropertyDescriptor",{
        apply(fn,self,args) {
          const k=units[rewrites];
          assert.equal(phase,"descriptor",path);
          assert.equal(self,ctx.Object,path);
          assert.equal(args.length,2,path);
          assert.equal(args[0],proto,path);
          assert.equal(args[1],k,path);
          descriptor=Reflect.apply(fn,self,args);
          claim(descriptor,ctx.Object.prototype);
          assert.deepEqual({...descriptor},prior.get(k),path);
          phase="present";
          return descriptor;
        }
      });
      hook(ctx.assert,"notSameValue",{
        apply(fn,self,args) {
          assert.equal(phase,"present",path);
          assert.equal(self,ctx.assert,path);
          assert.equal(args.length,3,path);
          assert.equal(args[0],descriptor,path);
          assert.equal(args[1],undefined,path);
          assert.equal(args[2],"Descriptor not found: "+units[rewrites],path);
          const out=Reflect.apply(fn,self,args);
          assert.equal(out,undefined,path);
          phase="install";
          return out;
        }
      });
      hook(ctx.Object,"defineProperty",{
        apply(fn,self,args) {
          const k=units[rewrites];
          assert.equal(phase,"install",path);
          assert.equal(self,ctx.Object,path);
          assert.equal(args.length,3,path);
          assert.equal(args[0],proto,path);
          assert.equal(args[1],k,path);
          assert.deepEqual(Object.getOwnPropertyDescriptor(proto,k),prior.get(k),path);
          const replacement=args[2];
          claim(replacement,ctx.Object.prototype);
          assert.deepEqual(Reflect.ownKeys(replacement),["get"],path);
          const f=replacement.get;
          assert.equal(typeof f,"function",path);
          assert.deepEqual(Object.getOwnPropertyDescriptor(replacement,"get"),field(f),path);
          assert.ok(!changed.has(f)&&f!==prior.get(k).get,path);
          changed.add(f);
          const ret=Reflect.apply(fn,self,args);
          assert.equal(ret,proto,path);
          assert.deepEqual(Object.getOwnPropertyDescriptor(proto,k),{...prior.get(k),get:f},path);
          phase=++rewrites===units.length?"actual":"descriptor";
          return ret;
        }
      });
    }
    hook(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"assert",path);
        assert.equal(self,ctx.assert,path);
        const extra=compare||poison?[]:[label];
        assert.deepEqual(Array.from(args),[left[index],left[index],...extra],path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,undefined,path);
        checks++;
        if(++index===left.length) phase=++round===n?"done":"expected";
        return out;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(phase,"done",path);
    assert.equal(ctx.formatter,df,path);
    assert.equal(ctx.actual,actual,path);
    assert.equal(ctx.expected,expected,path);
    assert.equal(checks,assertTotal,path);
    assert.ok(checks>=n,path);
    assert.equal(objects.length,string?0:n,path);
    if(poison) {
      assert.equal(ctx.duration,objects[0],path);
      assert.equal(changed.size,units.length,path);
      assert.equal(ctx.desc,descriptor,path);
    } else {
      assert.equal(ctx.durations.length,n,path);
      const k=string?"string":"object";
      for(const [i,row] of Array.from(ctx.durations).entries()) {
        claim(row,ctx.Object.prototype);
        assert.deepEqual(Reflect.ownKeys(row),[k,"durationLike"],path);
        assert.equal(row[k],string?iso[i]:objects[i],path);
        assert.equal(row.durationLike,bags[i],path);
      }
    }
    return round;
  } finally {
    for(const restore of undo) restore();
  }
}
