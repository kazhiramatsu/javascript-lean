import assert from "node:assert/strict";

const pattern = /^test\/intl402\/Temporal\/(PlainDate|PlainDateTime|PlainMonthDay|PlainYearMonth|ZonedDateTime)\/from\/(islamic(?:-rgsa)?)\.js$/;

export function calendarFallbackSite(path) {
  const m = pattern.exec(path);
  if (!m) return;
  return { profile:"temporalCalendarFallback", family:m[1], id:m[2],
    features:["Temporal","Intl.Era-monthcode"] };
}

// The untouched script runs first. In another realm trace the native
// algorithm's reads as well as both error objects seen by assert.throws.
export function observeCalendarFallback(row,script,ctx) {
  const {path} = row;
  const {family,id} = calendarFallbackSite(path);
  const holder = ctx.Temporal[family];
  const errors = new Set();
  const reads = [];
  let claims = 0, active = false;
  function wrap(o,k,apply) {
    const d = Object.getOwnPropertyDescriptor(o,k);
    Object.defineProperty(o,k,{...d,value:new Proxy(d.value,{apply})});
  }
  wrap(ctx.assert,"throws",(fn,self,args)=>{
    assert.equal(self,ctx.assert,path);
    assert.equal(args[0],ctx.RangeError,path);
    assert.ok(!active && claims < 2,path);
    assert.equal(errors.size,claims,path);
    active = true;
    const result = Reflect.apply(fn,self,args);
    active = false;
    assert.equal(errors.size,++claims,path);
    return result;
  });
  wrap(holder,"from",(fn,self,args)=>{
    assert.equal(self,holder,path);
    assert.ok(active && errors.size === claims,path);
    assert.equal(args.length,1,path);
    const [x] = args;
    if (claims === 0) {
      assert.equal(Object.getPrototypeOf(x),ctx.Object.prototype,path);
      const prop = Object.getOwnPropertyDescriptor(x,"calendar");
      assert.deepEqual(prop,{value:id,writable:true,enumerable:true,configurable:true},path);
      args[0] = new Proxy(x,{get(target,key,receiver) {
        reads.push(key);
        return Reflect.get(target,key,receiver);
      }});
    } else {
      assert.equal(typeof x,"string",path);
      assert.ok(x.endsWith("[u-ca="+id+"]"),path);
    }
    try { Reflect.apply(fn,self,args); }
    catch (e) {
      assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
      assert.equal(e.constructor,ctx.RangeError,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      throw e;
    }
    assert.fail("expected calendar rejection in "+path);
  });
  assert.equal(script.runInContext(ctx,{timeout:1000}),undefined,path);
  assert.deepEqual(reads,["calendar"],path);
  assert.equal(claims,2,path);
  assert.equal(errors.size,2,path);
}
