import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/formatRange/fails-on-distinct-temporal-types.js","9b22ec28331cd69f2db1ecc009c93b958ec9109b834c177b5c2004462c00f684"],
  ["test/intl402/DateTimeFormat/prototype/formatRange/to-datetime-formattable-with-different-arg-kinds.js","76f80e11480bee77fbe41bbdb4b7df8384e57c102c724bee6fc234ef33ab33ac"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/fails-on-distinct-temporal-types.js","cd32c1ce9a7b680e280b995f944f373dce84f53bf57a0bfb6fce862af936452e"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/to-datetime-formattable-with-different-arg-kinds.js","cf7b612de1c6bbbe47136ae456091ee20e805d68593f1eb73000e1c82dac85df"]
]);
export const intlDateKindSite=path=>files.has(path);
export function intlDateKindMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlDateKind",path);
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const zone="America/Kentucky/Louisville";
const field=value=>({value,enumerable:true,writable:true,configurable:true});
const matrix=path=>path.endsWith("/fails-on-distinct-temporal-types.js");
const method=path=>path.includes("/formatRangeToParts/")?"formatRangeToParts":"formatRange";
export const intlDateKindCount=path=>matrix(path)?56:14;
function specs(grid) {
  return grid?[
    ["Date",1580527800000],["Instant",0n],["PlainDate",2000,5,2],
    ["PlainDateTime",2000,5,2,12,34,56,987,654,321],["PlainMonthDay",5,2],
    ["PlainTime",13,37],["PlainYearMonth",2019,6],["ZonedDateTime",0n,zone],
  ]:[
    ["PlainDate",1970,1,1],["PlainDateTime",1970,1,1],["PlainTime"],["PlainYearMonth",1970,1],
    ["PlainMonthDay",1,1],["ZonedDateTime",0n,"UTC"],["Instant",0n],
  ];
}

export function preflightIntlDateKind(ctx,path) {
  assert.ok(files.has(path),path);
  const tf=ctx.Temporal,grid=matrix(path);
  for(const [name] of specs(grid)) assert.equal(typeof (name==="Date"?ctx:tf)[name],"function",path);
  const id=new tf.ZonedDateTime(0n,grid?zone:"UTC").timeZoneId;
  assert.equal(typeof id,"string",path);
  assert.ok(id.length>0,path);
  assert.equal(typeof ctx.Intl.DateTimeFormat.prototype[method(path)],"function",path);
  return true;
}

// Run on a fresh initialized realm after the untouched original. The
// presence of a TypeError alone cannot certify that both conversions ran.
export function traceIntlDateKind(ctx,script,path) {
  assert.ok(files.has(path),path);
  const grid=matrix(path),name=method(path),ctors=specs(grid);
  const labels=ctors.map(([k])=>k.toLowerCase());
  const tf=ctx.Temporal,DateCtor=ctx.Date,DF=ctx.Intl.DateTimeFormat;
  const undo=[],unique=new Set(),objects=[],groups=new Map(),errors=new Set(),queue=[];
  const hook=(o,k,traps)=>hookNumberUnit(undo,o,k,traps,path);
  function fresh(x,prototype) {
    assert.equal(Object.getPrototypeOf(x),prototype,path);
    assert.ok(!unique.has(x),path);
    unique.add(x);
  }
  if(grid) {
    for(let a=0;a<ctors.length;++a) for(let b=0;b<ctors.length;++b)
      if(a!==b) queue.push({a,b,message:"formatRange: bad arguments ("+labels[a]+" and "+labels[b]+")"});
  } else {
    for(let i=0;i<ctors.length;++i) queue.push({a:-1,b:i},{a:i,b:-1});
  }
  let dtf,instances,user,outer,inner,active,observed=0,same=0,loops=0;
  function watchCounter() {
    user=ctx.invalidDateValue;
    fresh(user,ctx.Object.prototype);
    assert.deepEqual(Reflect.ownKeys(user),["valueOf"],path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(user,"valueOf"),field(user.valueOf),path);
    assert.equal(ctx.callCount,0,path);
    assert.equal(ctx.objects.length,7,path);
    for(const [i,x] of objects.entries()) assert.equal(ctx.objects[i],x,path);
    hook(user,"valueOf",{apply(fn,self,args) {
      assert.equal(active?.phase,"converting",path);
      assert.equal(self,user,path);
      assert.equal(args.length,0,path);
      assert.equal(ctx.callCount,observed,path);
      active.effects.push("valueOf");
      const n=Reflect.apply(fn,self,args);
      assert.ok(Number.isNaN(n),path);
      assert.equal(ctx.callCount,observed+1,path);
      return n;
    }});
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(dtf,undefined,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.deepEqual(Array.from(args),grid?["en-US"]:[],path);
      assert.equal(objects.length,grid?0:7,path);
      dtf=Reflect.construct(fn,args,target);
      fresh(dtf,DF.prototype);
      if(!grid) watchCounter();
      return dtf;
    }});
    for(const [type] of ctors) {
      const holder=type==="Date"?ctx:tf;
      hook(holder,type,{construct(fn,args,target) {
        assert.equal(!!dtf,grid,path);
        assert.equal(target,holder[type],path);
        assert.deepEqual([type,...args],ctors[objects.length],path);
        const x=Reflect.construct(fn,args,target);
        fresh(x,fn.prototype);
        objects.push(x);
        if(type==="Date") assert.equal(x.getTime(),args[0],path);
        return x;
      }});
      if(type!=="Date") hook(holder[type].prototype,"valueOf",{apply(){
        assert.fail(path+" unexpected "+type+".valueOf()");
      }});
    }
    if(grid) {
      for(const key of [ctx.Symbol.toPrimitive,"valueOf"]) {
        hook(DateCtor.prototype,key,{apply(fn,self,args) {
          assert.equal(active?.phase,"converting",path);
          assert.equal(self,objects[0],path);
          const exotic=typeof key==="symbol";
          assert.deepEqual(Array.from(args),exotic?["number"]:[],path);
          active.effects.push(exotic?"hint:number":"date:valueOf");
          const ms=Reflect.apply(fn,self,args);
          assert.equal(ms,1580527800000,path);
          return ms;
        }});
      }
      hook(ctx.Object,"entries",{apply(fn,self,args) {
        assert.equal(self,ctx.Object,path);
        assert.equal(args.length,1,path);
        assert.equal(objects.length,8,path);
        assert.equal(active,undefined,path);
        if(!groups.size) {
          instances=args[0];
          fresh(instances,ctx.Object.prototype);
        }
        assert.equal(args[0],instances,path);
        assert.equal(groups.size,outer===undefined?0:outer+1,path);
        assert.deepEqual(Reflect.ownKeys(instances),labels,path);
        const list=Reflect.apply(fn,self,args);
        fresh(list,ctx.Array.prototype);
        assert.equal(list.length,8,path);
        for(const [i,k] of labels.entries()) {
          assert.deepEqual(Object.getOwnPropertyDescriptor(instances,k),field(objects[i]),path);
          const pair=list[i];
          fresh(pair,ctx.Array.prototype);
          assert.equal(pair.length,2,path);
          assert.equal(pair[0],k,path);
          assert.equal(pair[1],objects[i],path);
        }
        groups.set(list,outer===undefined?"outer":"inner");
        return list;
      }});
      hook(ctx.Array.prototype,"forEach",{apply(fn,self,args) {
        const level=groups.get(self);
        assert.ok(level,path);
        assert.equal(args.length,1,path);
        let next=0;
        const callback=new Proxy(args[0],{apply(call,receiver,values){
          const i=next++;
          assert.equal(receiver,undefined,path);
          assert.equal(values.length,3,path);
          assert.equal(values[0],self[i],path);
          assert.equal(values[1],i,path);
          assert.equal(values[2],self,path);
          if(level==="outer") outer=i;
          else inner=i;
          const before=observed;
          const ret=Reflect.apply(call,receiver,values);
          assert.equal(ret,undefined,path);
          assert.equal(observed-before,level==="outer"?7:(i===outer?0:1),path);
          if(level==="outer") outer=undefined;
          else inner=undefined;
          return ret;
        }});
        const ret=Reflect.apply(fn,self,[callback]);
        assert.equal(next,8,path);
        assert.equal(ret,undefined,path);
        ++loops;
        return ret;
      }});
    }
    hook(DF.prototype,name,{apply(fn,self,args) {
      assert.equal(active?.phase,"enter",path);
      assert.equal(self,dtf,path);
      const {a,b}=active.row;
      assert.equal(args.length,2,path);
      assert.equal(args[0],a<0?user:objects[a],path);
      assert.equal(args[1],b<0?user:objects[b],path);
      active.phase="converting";
      try {
        Reflect.apply(fn,self,args);
      } catch(error) {
        assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
        assert.ok(!errors.has(error),path);
        errors.add(error);
        const effects=grid?(a===0||b===0?["hint:number","date:valueOf"]:[]):["valueOf"];
        assert.deepEqual(active.effects,effects,path);
        if(!grid) assert.equal(ctx.callCount,observed+1,path);
        active.phase="failed";
        throw error;
      }
      assert.fail(path+" range unexpectedly returned");
    }});
    hook(ctx.assert,"throws",{apply(fn,self,args) {
      const row=queue[observed];
      assert.ok(row,path);
      assert.equal(active,undefined,path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,grid?3:2,path);
      assert.equal(args[0],ctx.TypeError,path);
      assert.equal(typeof args[1],"function",path);
      if(grid) {
        assert.equal(row.a,outer,path);
        assert.equal(row.b,inner,path);
        assert.equal(args[2],row.message,path);
      } else {
        assert.equal(same,Math.floor(observed/2)*3+1+observed%2,path);
        assert.equal(ctx.callCount,observed,path);
      }
      active={row,phase:"enter",effects:[]};
      const ret=Reflect.apply(fn,self,args);
      assert.equal(active.phase,"failed",path);
      assert.equal(ret,undefined,path);
      ++observed;
      active=undefined;
      return ret;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.ok(!grid,path);
      assert.equal(active,undefined,path);
      assert.equal(self,ctx.assert,path);
      assert.equal(ctx.i,Math.floor(same/3),path);
      assert.equal(ctx.object,objects[ctx.i],path);
      const count=ctx.i*2+same%3;
      assert.equal(count,observed,path);
      assert.deepEqual(Array.from(args),[count,count],path);
      const ret=Reflect.apply(fn,self,args);
      assert.equal(ret,undefined,path);
      ++same;
      return ret;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(active,undefined,path);
    assert.equal(errors.size,queue.length,path);
    assert.equal(observed,queue.length,path);
    assert.equal(same,grid?0:21,path);
    assert.equal(groups.size,grid?9:0,path);
    assert.equal(loops,groups.size,path);
    if(!grid) {
      assert.equal(ctx.dtf,dtf,path);
      assert.equal(ctx.i,7,path);
      assert.equal(ctx.object,objects[6],path);
      assert.equal(ctx.callCount,14,path);
    }
    return observed;
  } finally {
    for(const restore of undo) restore();
  }
}
