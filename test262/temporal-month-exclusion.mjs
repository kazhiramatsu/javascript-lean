import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainYearMonth|PlainMonthDay|ZonedDateTime)\/from\/invalid-month-codes-hebrew\.js$/;
export function monthExclusionSite(path) {
  const hit = shape.exec(path);
  if (!hit) return;
  return {profile:"temporalMonthExclusion",family:hit[1],features:["Temporal","Intl.Era-monthcode"]};
}

export function observeMonthExclusion(row,script,ctx) {
  const {path} = row, {family} = monthExclusionSite(path);
  const C = ctx.Temporal[family], seen = new Set(), undo = [];
  const md = family==="PlainMonthDay", clock = family.endsWith("DateTime");
  const phases = md ? [undefined,"constrain","reject"] : [undefined,undefined];
  const probes = Array.from({length:12},(_,i)=>i+1).filter(i=>i!==5);
  const messages = md ? [
    "M13 should not be a valid month code for hebrew calendar",
    "M13 should not be valid for hebrew calendar even with constrain overflow",
    "M13 should not be valid for hebrew calendar with reject overflow"
  ] : Array(2).fill("M13 should not be a valid month code");
  const total = phases.length+probes.length;
  const fresh = (value,proto)=>{
    assert.equal(Object.getPrototypeOf(value),proto,path);
    assert.ok(!seen.has(value),path);
    seen.add(value);
  };
  function watch(obj,key,apply) {
    const old = Object.getOwnPropertyDescriptor(obj,key);
    Object.defineProperty(obj,key,{...old,value:new Proxy(old.value,{apply})});
    undo.push(()=>Object.defineProperty(obj,key,old));
  }
  const global = i => {
    const d = Object.getOwnPropertyDescriptor(ctx,"i");
    assert.deepEqual([d.value,d.writable,d.enumerable,d.configurable],[i,true,true,false],path);
  };
  let at = 0, active = false, thrown, digits, padded;
  assert.equal(Object.hasOwn(ctx,"i"),false,path);
  try {
    watch(ctx.Number.prototype,"toString",(fn,self,args)=>{
      const i = probes[at-phases.length];
      assert.ok(!active && digits===undefined && i!==undefined,path);
      global(i);
      assert.equal(self,i,path);
      assert.equal(args.length,0,path);
      digits = Reflect.apply(fn,self,args);
      assert.equal(digits,String(i),path);
      return digits;
    });
    watch(ctx.String.prototype,"padStart",(fn,self,args)=>{
      assert.ok(!active && digits!==undefined && padded===undefined,path);
      assert.equal(self,digits,path);
      assert.deepEqual(Array.from(args),[2,"0"],path);
      padded = Reflect.apply(fn,self,args);
      assert.equal(padded,("0"+digits).slice(-2),path);
      return padded;
    });
    watch(C,"from",(fn,self,args)=>{
      assert.ok(active && thrown===undefined,path);
      assert.equal(self,C,path);
      const [fields,opts] = args, i = probes[at-phases.length];
      const intro = at<phases.length, mode = phases[at];
      global(intro?undefined:i);
      fresh(fields,ctx.Object.prototype);
      const code = intro?"M13":"M"+padded+"L";
      if (!intro) assert.equal(code,"M"+String(i).padStart(2,"0")+"L",path);
      const want = md && intro ? {calendar:"hebrew",monthCode:code,day:1} : {
        ...(md?{}:{year:at===1?5781:5779}),monthCode:code,...(family==="PlainYearMonth"?{}:{day:1}),
        ...(clock?{hour:12,minute:34}:{}),...(family==="ZonedDateTime"?{timeZone:"UTC"}:{}),
        calendar:"hebrew"
      };
      assert.deepEqual(Reflect.ownKeys(fields),Object.keys(want),path);
      assert.deepEqual({...fields},want,path);
      assert.equal(args.length,mode?2:1,path);
      if (mode) {
        fresh(opts,ctx.Object.prototype);
        assert.deepEqual(Reflect.ownKeys(opts),["overflow"],path);
        assert.equal(opts.overflow,mode,path);
      }
      try { Reflect.apply(fn,self,args); }
      catch (error) {
        fresh(error,ctx.RangeError.prototype);
        assert.equal(error.constructor,ctx.RangeError,path);
        thrown = error;
        throw error;
      }
      assert.fail(path);
    });
    watch(ctx.assert,"throws",(fn,self,args)=>{
      assert.ok(!active && at<total,path);
      assert.equal(self,ctx.assert,path);
      const [ctor,callback,message] = args;
      assert.equal(ctor,ctx.RangeError,path);
      assert.equal(message,messages[at],path);
      assert.equal(args.length,at<phases.length?3:2,path);
      active = true;
      const result = Reflect.apply(fn,self,[ctor,()=>{
        try { callback(); }
        catch (error) {
          assert.equal(error,thrown,path);
          throw error;
        }
      },...args.slice(2)]);
      assert.ok(thrown,path);
      active = false;
      thrown = digits = padded = undefined;
      at++;
      return result;
    });
    assert.equal(script.runInContext(ctx,{timeout:2300}),undefined,path);
    assert.equal(at,total,path);
    assert.equal(seen.size,total*2+(md?2:0),path);
    global(13);
    const result = new Script("[calendar,typeof monthCode]").runInContext(ctx,{timeout:1000});
    assert.deepEqual(Array.from(result),["hebrew","undefined"],path);
  } finally {
    for (const restore of undo.reverse()) restore();
  }
}
