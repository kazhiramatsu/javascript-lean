import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const [instance,borrow,base,prototype]=[
  ["test/intl402/PluralRules/internals.js","be6cf6b3de3b4e354ae0c8f2f3a99e638f135000a8e709b8b9cc032b151874b4"],
  ["test/intl402/PluralRules/prototype/bind.js","1531a296c23ef5bd96537edf6dba27700c2d1560e117c7c51428b2d09d0d73e7"],
  ["test/intl402/PluralRules/prototype/builtins.js","0839f6e6566dcada50e3d35c7a2d409be7cd858c23b5abdf2561246c55bb652c"],
  ["test/intl402/PluralRules/prototype/prototype.js","7ddad8ff19a0d844f71375a222f1666078dbdafcb74349918e119363b6a09afc"]
];
const files=new Map([instance,borrow,base,prototype]);
export const intlPluralMembersSite=path=>files.has(path);
export const intlPluralMembersCount=path=>path===borrow[0]?14:path===prototype[0]?1:
  path===instance[0]||path===base[0]?2:0;
export function intlPluralMembersMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlPluralMembers",path);
  assert.equal(row.sha256,files.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function traceIntlPluralMembers(ctx,script,path) {
  assert.ok(files.has(path),path);
  const undo=[];
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  try {
    if(path===instance[0]||path===base[0]) return shape(ctx,script,path,hook);
    return rejected(ctx,script,path,hook);
  } finally {
    for(const restore of undo) restore();
  }
}

function shape(ctx,script,path,hook) {
  const fresh=path===instance[0],proto=ctx.Intl.PluralRules.prototype,seen=[];
  let item=proto;
  const wanted=fresh?proto:ctx.Object.prototype;
  if(fresh) hook(ctx.Intl,"PluralRules",{construct(fn,args,target) {
    assert.equal(target,ctx.Intl.PluralRules,path);
    assert.equal(args.length,0,path);
    item=Reflect.construct(fn,args,fn);
    assert.notEqual(item,proto,path);
    seen.push("new");
    return item;
  }});
  for(const key of ["getPrototypeOf","isExtensible"]) hook(ctx.Object,key,{apply(fn,self,args) {
    assert.equal(self,ctx.Object,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],item,path);
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,key==="getPrototypeOf"?wanted:true,path);
    seen.push(key);
    return out;
  }});
  const tag="Prototype of object constructed by Intl.PluralRules isn't Intl.PluralRules.prototype; got ";
  const label=fresh?tag+"[object Intl.PluralRules]":
    "Built-in prototype objects must have Object.prototype as their prototype.";
  hook(ctx.assert,"sameValue",{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],wanted,path);
    assert.equal(args[1],wanted,path);
    assert.equal(args[2],label,path);
    seen.push("same");
    return Reflect.apply(fn,self,args);
  }});
  hook(ctx,"assert",{apply(fn,self,args) {
    assert.deepEqual(Array.from(args),[true,fresh?"Object constructed by Intl.PluralRules must be extensible.":
      "Built-in objects must be extensible."],path);
    seen.push("assert");
    return Reflect.apply(fn,self,args);
  }});
  assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
  assert.deepEqual(seen,fresh?["new","getPrototypeOf","same","isExtensible","assert"]:
    ["isExtensible","assert","getPrototypeOf","same"],path);
  if(fresh) {
    assert.equal(ctx.obj,item,path);
    assert.equal(ctx.actualPrototype,proto,path);
  }
  return 2;
}

function rejected(ctx,script,path,hook) {
  const nested=path===borrow[0],proto=ctx.Intl.PluralRules.prototype;
  const keys=nested?["select","resolvedOptions"]:["select"];
  const expected=intlPluralMembersCount(path);
  let labels,subjects,names=0,entered=false,visits=0,checked=0;
  const errors=new Set();
  if(nested) hook(ctx.Object,"getOwnPropertyNames",{apply(fn,self,args) {
    assert.equal(self,ctx.Object,path);
    assert.equal(names++,0,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],ctx.functions,path);
    assert.equal(Object.getPrototypeOf(args[0]),ctx.Object.prototype,path);
    for(const key of keys) assert.equal(ctx.functions[key],proto[key],path);
    const out=Reflect.apply(fn,self,args);
    assert.deepEqual(Array.from(out),keys,path);
    assert.equal(Object.getPrototypeOf(ctx.invalidTargets),ctx.Array.prototype,path);
    const [,,,,,array,object]=ctx.invalidTargets;
    assert.equal(Object.getPrototypeOf(array),ctx.Array.prototype,path);
    assert.equal(Object.getPrototypeOf(object),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(array),["length"],path);
    assert.deepEqual(Reflect.ownKeys(object),[],path);
    subjects=[undefined,null,true,0,"PluralRules",array,object];
    for(let i=0;i<subjects.length;i++) assert.equal(ctx.invalidTargets[i],subjects[i],path);
    assert.equal(ctx.invalidTargets.length,subjects.length,path);
    labels=["undefined","null","true","0","PluralRules","","[object Object]"];
    return out;
  }});
  for(const key of keys) hook(proto,key,{apply(fn,self,args) {
    assert.ok(entered&&visits===checked,path);
    assert.equal(key,keys[Math.floor(checked/7)],path);
    assert.equal(self,nested?subjects[checked%7]:proto,path);
    assert.deepEqual(Array.from(args),nested?[]:[0],path);
    visits++;
    try { return Reflect.apply(fn,self,args); }
    catch(e) {
      assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
      errors.add(e);
      throw e;
    }
  }});
  hook(ctx.assert,"throws",{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,3,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(typeof args[1],"function",path);
    assert.ok(!entered&&checked<expected,path);
    const label=nested?"Calling "+keys[Math.floor(checked/7)]+" on "+labels[checked%7]+" was not rejected.":
      "Intl.PluralRules.prototype is not an object that has been initialized as an Intl.PluralRules";
    assert.equal(args[2],label,path);
    entered=true;
    const out=Reflect.apply(fn,self,args);
    entered=false;
    checked++;
    assert.equal(visits,checked,path);
    assert.equal(errors.size,checked,path);
    return out;
  }});
  assert.equal(script.runInContext(ctx,{timeout:2200}),undefined,path);
  assert.equal(names,nested?1:0,path);
  assert.equal(checked,expected,path);
  return checked;
}
