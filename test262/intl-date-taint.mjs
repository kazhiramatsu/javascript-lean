import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/taint-Object-prototype.js","1a47eb4b7b0e81d2be98bb02414df5e15082930b9b51cb9f184538a4bd553a0d"]
]);
export const intlDateTaintSite=path=>files.has(path);
export function intlDateTaintMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDateTaint",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["testIntl.js"],["assert.js","sta.js","testIntl.js"],
      ["sloppy","strict"]],path);
}

export function observeIntlDateTaint(row,script,ctx) {
  const {path}=row;
  intlDateTaintMetadata(row,"intlDateTaint");
  const bases=["weekday","era","year","month","day","hour","minute","second","inDST"];
  const keys=bases.flatMap(k=>[k,"__"+k,"_"+k,k+"_",k+"__"]);
  const proto=ctx.Object.prototype, fp=ctx.Intl.DateTimeFormat.prototype;
  const desc=Object.getOwnPropertyDescriptor(fp,"format");
  const undo=[],defs=new Map();
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  let phase=0,invoked=0,owner,result;
  for(const k of keys) assert.ok(!Object.hasOwn(proto,k),path);
  try {
    hook(ctx,"taintProperties",{apply(fn,self,args) {
      assert.equal(phase++,0,path);
      assert.equal(args.length,1,path);
      assert.deepEqual(Array.from(args[0]),bases,path);
      const out=Reflect.apply(fn,self,args);
      assert.equal(out,undefined,path);
      assert.deepEqual(Array.from(defs.keys()),keys,path);
      phase++;
      return out;
    }});
    hook(ctx.Object,"defineProperty",{apply(fn,self,args) {
      const [obj,k,d]=args;
      if(obj!==proto) return Reflect.apply(fn,self,args);
      assert.equal(phase,1,path);
      assert.equal(args.length,3,path);
      assert.equal(k,keys[defs.size],path);
      assert.deepEqual(Reflect.ownKeys(d),["set","enumerable","configurable"],path);
      assert.deepEqual([typeof d.set,d.set.length,d.enumerable,d.configurable],
        ["function",1,false,true],path);
      const set=new Proxy(d.set,{apply(target,receiver,values) {
        invoked++;
        return Reflect.apply(target,receiver,values);
      }});
      d.set=set;
      const out=Reflect.apply(fn,self,args);
      assert.equal(out,proto,path);
      const expected={set,get:undefined,enumerable:false,configurable:true};
      assert.deepEqual(Object.getOwnPropertyDescriptor(proto,k),expected,path);
      defs.set(k,expected);
      return out;
    }});
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      assert.equal(phase++,2,path);
      assert.equal(args.length,0,path);
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      owner=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(owner),fp,path);
      return owner;
    }});
    const get=new Proxy(desc.get,{apply(fn,self,args) {
      assert.equal(phase++,3,path);
      assert.equal(self,owner,path);
      assert.equal(args.length,0,path);
      return new Proxy(Reflect.apply(fn,self,args),{apply(receiver,thisArg,values) {
        assert.equal(phase++,4,path);
        assert.equal(thisArg,owner,path);
        assert.equal(values.length,0,path);
        result=Reflect.apply(receiver,thisArg,values);
        assert.equal(typeof result,"string",path);
        return result;
      }});
    }});
    Object.defineProperty(fp,"format",{...desc,get});
    undo.unshift(()=>Object.defineProperty(fp,"format",desc));
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.equal(ctx.format,owner,path);
    assert.equal(ctx.time,result,path);
    assert.deepEqual([phase,invoked,defs.size],[5,0,45],path);
    for(const [key,d] of defs) assert.deepEqual(Object.getOwnPropertyDescriptor(proto,key),d,path);
    return defs.size;
  } finally { for(const restore of undo) restore(); }
}
