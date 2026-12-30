import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/time-clip-near-time-boundaries.js","e62b93d5d6d677ecf7d754e653f8029ae70d92a7d661c482e0b5c642d1160c90"],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/time-clip-near-time-boundaries.js","87c64986bd6cf390f6cc0976400da231ae4242a5740fad80f55ea03e2e949896"],
  ["test/intl402/DateTimeFormat/prototype/formatRange/argument-near-time-boundaries.js","56c5a0fa8fa42156adeb3988ee0fc19de5ea5a00a7526f0b9e0b67b49889741e"],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/argument-near-time-boundaries.js","4586ccc22efdef38a1fb9cc55cfaee5202f592c54f2428071cefa2303489ff70"]
]);
const limit=8640000000000000;
export const intlDateEdgeSite=path=>files.has(path);
function methodOf(path) {
  assert.ok(files.has(path),path);
  return path.split("/").at(-2);
}
const pairOf=path=>methodOf(path).startsWith("formatRange");
export const intlDateEdgeCount=path=>pairOf(path)?8:6;
export function intlDateEdgeMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlDateEdge",path);
  assert.equal(row.sha256,files.get(path),path);
  const features=pairOf(path)?["Intl.DateTimeFormat-formatRange"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,["dateConstants.js"],["assert.js","sta.js","dateConstants.js"],
      ["sloppy","strict"]],path);
}
export function preflightIntlDateEdge(ctx,path) {
  const method=methodOf(path);
  assert.equal(ctx.start_of_time,-limit,path);
  assert.equal(ctx.end_of_time,limit,path);
  assert.equal(typeof ctx.Date.now,"function",path);
  const d=Object.getOwnPropertyDescriptor(ctx.Intl.DateTimeFormat.prototype,method);
  assert.equal(typeof (method==="format"?d.get:d.value),"function",path);
  return intlDateEdgeCount(path);
}

function schedule(pair,now) {
  return pair ? [[-limit-1,now],[now,-limit-1],[-limit,now],[-limit+1,now],
    [now,limit-1],[now,limit],[limit+1,now],[now,limit+1]]
    : [[-limit-1],[-limit],[-limit+1],[limit-1],[limit],[limit+1]];
}

// No overrides of Array methods. Keep the bound function stable across
// repeated getter reads. Observe the method receiver before delegation.
export function watchDateMethod(undo,DF,method,instance,invoke,path) {
  if(method!=="format") {
    hookNumberUnit(undo,DF.prototype,method,{apply:invoke},path);
    return;
  }
  const d=Object.getOwnPropertyDescriptor(DF.prototype,method);
  let bound,wrapper;
  Object.defineProperty(DF.prototype,method,{...d,get:new Proxy(d.get,{apply(fn,self,args) {
    assert.equal(self,instance(),path);
    assert.equal(args.length,0,path);
    const result=Reflect.apply(fn,self,args);
    if(bound===undefined) {
      bound=result;
      wrapper=new Proxy(result,{apply:invoke});
    }
    assert.equal(result,bound,path);
    return wrapper;
  }})});
  undo.unshift(()=>Object.defineProperty(DF.prototype,method,d));
}

export function traceIntlDateEdge(ctx,script,path) {
  preflightIntlDateEdge(ctx,path);
  const DF=ctx.Intl.DateTimeFormat,method=methodOf(path),pair=pairOf(path);
  const parts=method.endsWith("ToParts"),kind=parts?"object":"string";
  const undo=[],errors=new Set(),arrays=new Set();
  let dtf,now,phase="new",i=0;
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  function invoke(fn,self,args) {
    assert.equal(self,dtf,path);
    const expected=schedule(pair,now)[i];
    assert.deepEqual(Array.from(args),expected,path);
    const bad=expected.some(x=>Math.abs(x)>limit);
    assert.equal(phase,bad?"try":"call",path);
    if(bad) {
      try { Reflect.apply(fn,self,args); }
      catch(e) {
        assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
        assert.ok(!errors.has(e),path);
        errors.add(e);
        phase="caught";
        throw e;
      }
      assert.fail(path+" unexpectedly returned");
    }
    const result=Reflect.apply(fn,self,args);
    assert.equal(typeof result,kind,path);
    if(parts) {
      assert.ok(Array.isArray(result)&&!arrays.has(result),path);
      assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
      arrays.add(result);
    }
    phase="checked";
    return result;
  }
  try {
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(phase,"new",path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,0,path);
      dtf=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(dtf),DF.prototype,path);
      phase=pair?"now":"call";
      return dtf;
    }});
    hook(ctx.Date,"now",{apply(fn,self,args) {
      assert.equal(phase,"now",path);
      assert.equal(self,ctx.Date,path);
      assert.equal(args.length,0,path);
      now=Reflect.apply(fn,self,args);
      assert.ok(Number.isSafeInteger(now)&&Math.abs(now)<=limit,path);
      phase="call";
      return now;
    }});
    watchDateMethod(undo,DF,method,()=>dtf,invoke,path);
    hook(ctx.assert,"throws",{apply(fn,self,args) {
      assert.equal(phase,"call",path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      phase="try";
      const r=Reflect.apply(fn,self,args);
      assert.equal(phase,"caught",path);
      phase="call"; i++;
      return r;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(phase,"checked",path);
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),[kind,kind],path);
      const r=Reflect.apply(fn,self,args);
      phase="call"; i++;
      return r;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(phase,"call",path);
    assert.equal(i,intlDateEdgeCount(path),path);
    assert.equal(errors.size,pair?4:2,path);
    assert.equal(arrays.size,parts?4:0,path);
    return i;
  } finally {
    for(const restore of undo) restore();
  }
}
