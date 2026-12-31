import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const pins=new Map([
  ["test/intl402/Locale/constructor-tag-tostring.js","9d70d4bd62e4c508c4344b2e68f823f7c1ffc1042db75c3d9f88e84b08059401"]
]);
export const intlLocaleConvertSite=path=>pins.has(path);

export function intlLocaleConvertMetadata(row,profile) {
  const {path}=row;
  assert.ok(pins.has(path),path);
  assert.equal(profile,"intlLocaleConvert",path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const sym=Symbol.toPrimitive;
const cases=[
  [[sym,"get"]],
  [[sym,"method"]],
  [["toString","get"],["valueOf","get"]],
  [["toString","method"],["valueOf","get"]],
  [["toString","missing"],["valueOf","get"]],
  [["toString","missing"],["valueOf","method"]],
  [["toString","method"],["valueOf","get"]],
  [["toString","method"],["valueOf","method"]]
];

function wrap(ctx,path,index,source,events,markers) {
  assert.equal(Object.getPrototypeOf(source),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(source),cases[index].map(x=>x[0]),path);
  const saved=new Map();
  const view=new Proxy(source,{
    get(object,key,receiver) {
      assert.equal(receiver,view,path);
      events.push(["lookup",key]);
      return Reflect.get(object,key,receiver);
    }
  });
  for(const [key,kind] of cases[index]) {
    const old=Object.getOwnPropertyDescriptor(source,key);
    assert.equal(old.enumerable,true,path);
    assert.equal(old.configurable,true,path);
    const data=kind!=="get",slot=data?"value":"get";
    if(data) assert.equal(old.writable,true,path); else assert.equal(old.set,undefined,path);
    if(kind==="missing") {assert.equal(old.value,undefined,path);continue;}
    assert.equal(typeof old[slot],"function",path);
    saved.set(key,old);
    const hook=new Proxy(old[slot],{
      apply(fn,self,args) {
        assert.equal(self,view,path);
        assert.deepEqual(Array.from(args),index===1?["string"]:[],path);
        events.push([kind,key]);
        try {
          const result=Reflect.apply(fn,self,args);
          assert.ok(index>=6&&key==="toString",path);
          assert.equal(Object.getPrototypeOf(result),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(result),[],path);
          markers.empty=result;
          return result;
        } catch(error) {
          assert.equal(markers.thrown,undefined,path);
          markers.thrown=error;
          throw error;
        }
      }
    });
    Object.defineProperty(source,key,{...old,[slot]:hook});
  }
  return [view,()=>{ for(const [key,descriptor] of saved) Object.defineProperty(source,key,descriptor); }];
}

function expected(i) {
  const result=[["lookup",sym]];
  if(i===0) return [...result,["get",sym]];
  if(i===1) return [...result,["method",sym],["hint","string"]];
  result.push(["lookup","toString"]);
  if(i===2||i===3) return [...result,[i===2?"get":"method","toString"]];
  if(i>=6) result.push(["method","toString"]);
  return [...result,["lookup","valueOf"],[i%2===0?"get":"method","valueOf"]];
}

export function traceIntlLocaleConvert(ctx,script,path) {
  assert.ok(pins.has(path),path);
  const undo=[],inputs=new Set(),errors=new Set(),discarded=new Set();
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let stage="expect",i=0,events=[];
  try {
    hook(ctx.assert,"throws",{apply(fn,self,args) {
      assert.equal(stage,"expect",path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.CustomError,path);
      assert.notEqual(ctx.CustomError,ctx.WrongCustomError,path);
      assert.equal(typeof args[1],"function",path);
      stage="callback";
      const result=Reflect.apply(fn,self,args);
      assert.equal(stage,"caught",path);
      assert.deepEqual(events,expected(i),path+" trial "+i);
      stage=++i===8?"done":"expect";
      return result;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(stage,"convert",path);
      assert.equal(i,1,path);
      assert.equal(self,ctx.assert,path);
      assert.deepEqual(Array.from(args),["string","string"],path);
      events.push(["hint",args[0]]);
      return Reflect.apply(fn,self,args);
    }});
    hook(ctx.Intl,"Locale",{construct(fn,args) {
      assert.equal(stage,"callback",path);
      assert.equal(args.length,1,path);
      assert.equal(inputs.has(args[0]),false,path);
      inputs.add(args[0]);
      events=[];
      const markers={};
      const [view,restore]=wrap(ctx,path,i,args[0],events,markers);
      stage="convert";
      try {
        return Reflect.construct(fn,[view]);
      } catch(error) {
        assert.equal(markers.thrown,error,path);
        assert.equal(Object.getPrototypeOf(error),ctx.CustomError.prototype,path);
        assert.equal(error.constructor,ctx.CustomError,path);
        assert.equal(errors.has(error),false,path);
        errors.add(error);
        if(i>=6) discarded.add(markers.empty);
        stage="caught";
        throw error;
      } finally {
        restore();
      }
    }});
    assert.equal(script.runInContext(ctx,{timeout:2100}),undefined,path);
    assert.equal(stage,"done",path);
    assert.deepEqual([inputs.size,errors.size,discarded.size],[8,8,2],path);
    assert.equal(discarded.has(undefined),false,path);
    return i;
  } finally {
    for(const restore of undo) restore();
  }
}
