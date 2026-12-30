import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { pinned } from "./function-checked.mjs";
import { sameChecks } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/AsyncGenerators/async-generator-declaration-in-modules.js",{"sha256":"616b110b303a61cba5a783dcc02e111fdb677d1380b8f6f6ebfcdb9a86b6ada1","kind":"checkpoint","probes":2,"profile":"smGeneratorJob"}],
]);

const profiles = new Map([["smGeneratorJob",{flags:[],modes:["sloppy","strict"]}]]);
const {verifyEval,requireSource}=pinned(cases,profiles);
export function smGeneratorJobProfile(path) { return cases.get(path)?.profile; }
export function validateSmGeneratorJob(row,profile) {
  const spec=cases.get(row.path);
  assert.ok(spec,row.path);
  assert.equal(profile,spec.profile,row.path);
  assert.equal(spec.sha256,row.sha256,row.path);
  assert.deepEqual([row.phase,row.type,row.features,row.flags,row.includes,row.modes,row.harness],
    ["positive",null,[],[],[],["sloppy","strict"],["assert.js","sta.js"]],row.path);
  return spec;
}

function observe(row,source,harness,mode,trace) {
  const {path}=row;
  const ctx=scriptContext({codeGeneration:{strings:false,wasm:false},microtaskMode:"afterEvaluate"});
  const run=(code,name=path+"#control")=>new Script(code,{filename:name}).runInContext(ctx,{timeout:1000});
  for (const name of row.harness) run(harness.get(name),name);
  const C=run("(async function*(){}).constructor");
  const proto=C.prototype.prototype;
  const home=ctx.Promise.prototype;
  const then=home.then;
  const subscribe=run("((then,apply)=>p=>{const rows=[];apply(then,p,[x=>{rows.push([true,x])},e=>{rows.push([false,e])}]);return rows;})(Promise.prototype.then,Reflect.apply)");
  const fulfilled=p=>{
    assert.equal(Object.getPrototypeOf(p),home,path);
    const rows=subscribe(p);
    run("void 0");
    assert.equal(rows.length,1,path);
    assert.equal(rows[0][0],true,path);
    return rows[0][1];
  };
  const events=[];
  let request,child,iterator,record,check;
  if (trace) {
    const mark=run("((then,apply,resolved)=>note=>apply(then,resolved,[()=>{note()}]))(Promise.prototype.then,Reflect.apply,Promise.resolve())");
    const wrap=run("'use strict'; ((f,note)=>function(){ note(this,arguments.length,arguments[0]); return Reflect.apply(f,this,arguments); })");
    check=sameChecks(ctx,path,[[true,true],["success","success"]]);
    ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
      apply(fn,self,args) {
        events.push(args[0]===true?"brand":"value");
        return Reflect.apply(fn,self,args);
      }
    });
    proto.next=new Proxy(proto.next,{
      apply(fn,self,args) {
        assert.equal(args.length,0,path);
        iterator=self;
        events.push("next");
        request=Reflect.apply(fn,self,args);
        return request;
      }
    });
    home.then=new Proxy(then,{
      apply(fn,self,args) {
        assert.equal(self,request,path);
        assert.equal(args.length,1,path);
        events.push("then");
        child=Reflect.apply(fn,self,[wrap(args[0],(receiver,n,item)=>{
          events.push(["reaction",receiver,n]);
          record=item;
        })]);
        // At registration the request is still pending. The implicit
        // await resumes ahead of this control, enqueuing the handler
        // behind it. An already fulfilled request would run it first.
        mark(()=>{events.push("marker");});
        events.push("return");
        return child;
      }
    });
  }
  const output=run((mode==="strict"?'"use strict";\n':"")+source,path);
  assert.equal(ctx.AsyncGenerator,C,path);
  assert.equal(Object.getPrototypeOf(ctx.f),C.prototype,path);
  assert.equal(Object.getPrototypeOf(ctx.f.prototype),proto,path);
  assert.equal(ctx.f.name,"f",path);
  assert.equal(fulfilled(output),undefined,path);
  if (!trace) return;
  check();
  assert.deepEqual(events,["brand","next","then","return","marker",["reaction",undefined,1],"value"],path);
  assert.equal(child,output,path);
  assert.notEqual(request,child,path);
  assert.equal(Object.getPrototypeOf(iterator),ctx.f.prototype,path);
  assert.equal(fulfilled(request),record,path);
  assert.equal(Object.getPrototypeOf(record),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(record),["value","done"],path);
  for(const [key,value] of [["value","success"],["done",true]]) {
    const d=Object.getOwnPropertyDescriptor(record,key);
    assert.equal(d.value,value,path);
    assert.ok(d.writable && d.enumerable && d.configurable,path);
  }
}

export function observeSmGeneratorJob({row,source,profile},harness) {
  const spec=validateSmGeneratorJob(row,profile);
  assert.equal(verifyEval(row,profile,harness),false,row.path);
  requireSource(row,spec,source);
  for (const mode of row.modes) {
    observe(row,source,harness,mode,false);
    observe(row,source,harness,mode,true);
  }
  return row.modes.length;
}
