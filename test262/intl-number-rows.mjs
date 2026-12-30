import assert from "node:assert/strict";
import {checkSignPieces} from "./intl-sign.mjs";

export function text(ps) {return ps.map(pair=>pair[1]).join("");}

function resolved(fmt,row,path) {
  const actual=fmt.resolvedOptions();
  const expected={locale:row.locale,numberingSystem:"latn",roundingMode:"halfExpand",
    roundingIncrement:1,trailingZeroDisplay:"auto",...row.info};
  for (const [key,value] of Object.entries(expected))
    assert.equal(actual[key],value,path+" "+key);
}

export function calibrate(ctx,path,rows) {
  for (const row of rows) {
    const fmt=new ctx.Intl.NumberFormat(row.locale,row.options);
    resolved(fmt,row,path);
    for (const {x,expect} of row.calls) {
      checkSignPieces(ctx,fmt.formatToParts(x),expect,path);
      assert.equal(fmt.format(x),text(expect),path);
    }
  }
}

// Run in a second fresh realm. The first run sees the untouched engine.
export function traceNumberRows(ctx,script,path,rows,parts) {
  const undo=[],checks=[];
  const proto=ctx.Intl.NumberFormat.prototype,instances=new Set(),captures=new Set(),objects=new Set();
  let receiver,row,position=0,lookups=0,index=0,cache,original;
  function patch(obj,key,handler,field="value") {
    const desc=Object.getOwnPropertyDescriptor(obj,key);
    const wrapped=new Proxy(desc[field],handler);
    Object.defineProperty(obj,key,{...desc,[field]:wrapped});
    undo.unshift(()=>Object.defineProperty(obj,key,desc));
    return wrapped;
  }
  function call(fn,self,args) {
    assert.equal(self,receiver,path);
    assert.equal(args.length,1,path);
    assert.equal(checks.length,0,path);
    const {x,expect:ps,message:msg} = row.calls[position++];
    assert.ok(Object.is(args[0],x),path);
    const out=Reflect.apply(fn,self,args);
    if (parts) {
      checkSignPieces(ctx,out,ps,path,objects);
      checks.push([true,true,msg+": expected is Array"],[true,true,msg+": actual is Array"],
        [ps.length,ps.length,msg+": length"]);
      ps.forEach(([t,v],i)=>{
        checks.push([t,t,msg+": parts["+i+"].type"],[v,v,msg+": parts["+i+"].value"]);
      });
    } else {
      const value=text(ps);
      assert.equal(out,value,path);
      checks.push(msg===undefined ? [value,value] : [value,value,msg]);
    }
    index++;
    return out;
  }
  try {
    const ctor=patch(ctx.Intl,"NumberFormat",{construct(fn,args,target){
      assert.equal(target,ctor,path);
      assert.equal(checks.length,0,path);
      assert.equal(position,row?.calls.length ?? 0,path);
      row=rows[instances.size];
      assert.ok(row,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],row.locale,path);
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual(Object.entries(args[1]),Object.entries(row.options),path);
      receiver=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(receiver),proto,path);
      assert.ok(!instances.has(receiver),path);
      instances.add(receiver);
      resolved(receiver,row,path);
      cache=original=undefined;
      position=0;
      return receiver;
    }});
    if (parts) patch(proto,"formatToParts",{apply:call});
    else patch(proto,"format",{apply(fn,self,args) {
      assert.equal(self,receiver,path);
      assert.equal(args.length,0,path);
      assert.equal(lookups++,index,path);
      const bound=Reflect.apply(fn,self,args);
      if (!cache) {
        assert.equal(typeof bound,"function",path);
        assert.equal(Object.getPrototypeOf(bound),ctx.Function.prototype,path);
        assert.ok(!captures.has(bound),path);
        captures.add(bound);
        original=bound;
        cache=new Proxy(bound,{apply:call});
      } else assert.equal(bound,original,path);
      return cache;
    }},"get");
    patch(ctx.assert,"sameValue",{apply(fn,self,args){
      assert.equal(self,ctx.assert,path);
      assert.ok(checks.length>0,path);
      assert.deepEqual(Array.from(args),checks.shift(),path);
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.equal(checks.length,0,path);
    const calls=rows.reduce((n,r)=>n+r.calls.length,0);
    assert.ok(calls>0,path);
    assert.equal(index,calls,path);
    assert.equal(instances.size,rows.length,path);
    assert.equal(lookups,parts ? 0 : index,path);
    assert.equal(captures.size,parts ? 0 : rows.length,path);
    return index;
  } finally {for(const restore of undo) restore();}
}
