import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const pins=new Map([
  ["test/intl402/Collator/legacy-regexp-statics-not-modified.js","2b2e1b5de49815479ba1a7bde6a7112d7ecae53ee1176d3fc5fda82c1236a931"],
  ["test/intl402/DateTimeFormat/legacy-regexp-statics-not-modified.js","6b29be81fa5ec663d75d225d4d3d677f13e8639fa03cb3cc6163b6e6f1cc08f9"],
  ["test/intl402/NumberFormat/legacy-regexp-statics-not-modified.js","afab203617179cd4468f22f514fe5c8738d394ce61d516ec17acbb5373743693"]
]);
const [collation,date,number]=pins.keys();
const rounds=new Map([
  [collation,[["Collator","de-DE-u-co-phonebk"]]],
  [date,[["DateTimeFormat","de-DE-u-ca-gregory"],
    ["DateTimeFormat","de-DE-u-ca-gregory",{timeZone:"UTC"}]]],
  [number,[["NumberFormat","de-DE-u-nu-latn"],
    ["NumberFormat","de-DE-u-nu-latn",{style:"currency",currency:"EUR"}]]]
]);
const props=["$1","$2","$3","$4","$5","$6","$7","$8","$9","$_","$*","$&","$+","$`","$'",
             "input","lastMatch","lastParen","leftContext","rightContext"];
const defaultValue=name=>name==="$*" ? undefined : "";

export const intlLegacyMatchSite=path=>pins.has(path);
export function intlLegacyMatchMetadata(row,profile) {
  const {path}=row;
  assert.equal(profile,"intlLegacyMatch",path);
  assert.ok(pins.has(path),path);
  assert.equal(row.sha256,pins.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["testIntl.js"],["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

export function preflightIntlLegacyMatch(ctx,path) {
  assert.ok(pins.has(path),path);
  assert.equal(typeof ctx.testForUnwantedRegExpChanges,"function",path);
  assert.equal(Object.getPrototypeOf(ctx.regExpProperties),ctx.Array.prototype,path);
  assert.deepEqual(Array.from(ctx.regExpProperties),props,path);
  const saved=ctx.regExpPropertiesDefaultValues;
  assert.equal(Object.getPrototypeOf(saved),null,path);
  assert.deepEqual(Reflect.ownKeys(saved),props,path);
  for (const key of props) {
    assert.deepEqual(Object.getOwnPropertyDescriptor(saved,key),
      {value:defaultValue(key),writable:true,configurable:true,enumerable:true},path+" "+key);
    if (key==="$*") {
      assert.equal(Reflect.has(ctx.RegExp,key),false,path);
    } else {
      const d=Object.getOwnPropertyDescriptor(ctx.RegExp,key);
      assert.equal(typeof d?.get,"function",path+" "+key);
      assert.equal(d.configurable,true,path+" "+key);
      assert.equal(d.enumerable,false,path+" "+key);
      // The scripts read each property. Legacy implementations may also
      // expose a setter on captures, which Get never calls.
      assert.ok(!Object.hasOwn(d,"value") && !Object.hasOwn(d,"writable"),path+" "+key);
      if (key==="input" || key==="$_") assert.equal(typeof d.set,"function",path+" "+key);
    }
  }
  return rounds.get(path).length*props.length;
}

function cleared(ctx,path) {
  for(const key of props) assert.equal(Reflect.get(ctx.RegExp,key),defaultValue(key),path+" "+key);
}

// Execute the pinned helper in a second realm. Leave RegExp's static
// descriptors and the global Array prototype intact. Only the private
// helper array receives a local forEach forwarder.
export function traceIntlLegacyMatch(ctx,script,path) {
  const count=preflightIntlLegacyMatch(ctx,path);
  const plan=rounds.get(path);
  const service=plan[0][0],proto=ctx.Intl[service].prototype;
  const undo=[],created=new Set(),tested=new Set();
  let phase="begin",turn=0,reads=0;
  function step(from,to) {
    assert.equal(phase,from,path+" round "+turn);
    phase=to;
  }
  const hook=(owner,key,hooks)=>hookNumberUnit(undo,owner,key,hooks,path);
  try {
    hook(ctx.RegExp.prototype,"test",{apply(fn,self,args) {
      step("reset","construct");
      assert.equal(Object.getPrototypeOf(self),ctx.RegExp.prototype,path);
      assert.ok(!tested.has(self),path); tested.add(self);
      assert.equal(self.source,"(?:)",path);
      assert.equal(self.flags,"",path);
      assert.equal(self.lastIndex,0,path);
      assert.deepEqual(Array.from(args),[""],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,true,path);
      assert.equal(self.lastIndex,0,path);
      cleared(ctx,path);
      return result;
    }});
    hook(ctx.Intl,service,{construct(fn,args) {
      step("construct","compare");
      const [name,...want]=plan[turn];
      assert.equal(name,service,path);
      assert.equal(args.length,want.length,path);
      assert.equal(args[0],want[0],path);
      if(want.length===2) {
        assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(args[1]),Reflect.ownKeys(want[1]),path);
        for(const [key,value] of Object.entries(want[1])) {
          assert.deepEqual(Object.getOwnPropertyDescriptor(args[1],key),
            {value,writable:true,enumerable:true,configurable:true},path+" "+key);
        }
      }
      const value=Reflect.construct(fn,args);
      assert.equal(Object.getPrototypeOf(value),proto,path);
      assert.ok(!created.has(value),path); created.add(value);
      cleared(ctx,path);
      return value;
    }});
    hook(ctx,"testForUnwantedRegExpChanges",{apply(fn,self,args) {
      step("begin","reset");
      assert.ok(turn<plan.length,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"function",path);
      assert.equal(Reflect.apply(fn,self,args),undefined,path);
      step("complete","begin");
      turn++;
    }});
    const list=ctx.regExpProperties;
    const forEach=list.forEach;
    assert.equal(Object.hasOwn(list,"forEach"),false,path);
    Object.defineProperty(list,"forEach",{configurable:true,
      value:new Proxy(forEach,{apply(fn,self,args) {
        step("compare","walking");
        assert.equal(self,list,path);
        assert.equal(args.length,1,path);
        assert.equal(typeof args[0],"function",path);
        let index=0;
        const visit=new Proxy(args[0],{apply(callback,receiver,invocation) {
          const [key,i,src]=invocation;
          assert.equal(invocation.length,3,path);
          assert.equal(src,list,path);
          assert.equal(i,index++,path);
          assert.equal(key,props[i],path);
          const result=Reflect.apply(callback,receiver,invocation);
          assert.equal(result,undefined,path);
          assert.equal(Reflect.get(ctx.RegExp,key),defaultValue(key),path);
          assert.equal(ctx.regExpPropertiesDefaultValues[key],defaultValue(key),path);
          reads++;
          return result;
        }});
        const value=Reflect.apply(fn,self,[visit]);
        assert.equal(index,props.length,path);
        step("walking","complete");
        return value;
      }})});
    undo.unshift(()=>Reflect.deleteProperty(list,"forEach"));
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(phase,"begin",path);
    assert.equal(turn,plan.length,path);
    assert.equal(reads,count,path);
    assert.equal(preflightIntlLegacyMatch(ctx,path),reads,path);
    return reads;
  } finally {
    for(const restore of undo) restore();
  }
}
