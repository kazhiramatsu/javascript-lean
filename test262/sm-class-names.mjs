// Only the digest-bound complete Script and helpers run with string
// compilation. Native, traced and alternative-display runs have separate
// disposable globals. Direct eval stays a direct eval in each of them.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

export const smClassNamesProfile = "smClassNames";
const path = "test/staging/sm/class/compPropNames.js";
const digest = "629948c709af73a5098cd124e4b8f3a1c80223cec27d1921272694fb8905f4c7";
const extra = "sm/assertThrowsValue.js";
const helpers = new Map([...scripts,[extra,"101f426e0b86f2b833248b509f09c55894865ea8aee41dc53748768ddab31b1a"]]);

export function validateSmClassNames(row,profile) {
  assert.equal(profile,smClassNamesProfile,path);
  assert.equal(row.path,path,path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[],[extra],[...helpers.keys()]],path);
}

const indices = Array.from({length:1000},(_,i)=>i);
const keys = [...indices.map(i=>"foo"+i),"bar"];
const code = "({" + indices.map(i=>"['foo' + "+i+"]: 'ok', ").join("") + "['bar']: 'ok'});";
const dense = [1,2,3,4,5,6,7,8];
const expected = [
  "a","b","a","b","a","b","a","b",1,2,3,
  true,true,true,4,0,2,2,2,2,3,0,1,2,...dense,...dense,2999,
  ...Array(1001).fill("ok"),false,1,false,2,true,2,3,3,2,5,4,"abcde",1,2,3
];
const throwSites = [1050,1052,1056];

function published(ctx,mode) {
  const own = Object.getOwnPropertyDescriptor(ctx,"field1");
  if (mode === "strict") assert.equal(own,undefined,path);
  else assert.deepEqual(own,{value:1,writable:true,enumerable:true,configurable:true},path);
  assert.equal("field2" in ctx,false,path);
}

function data(object,key,value) {
  assert.deepEqual(Object.getOwnPropertyDescriptor(object,key),
    {value,writable:true,enumerable:true,configurable:true},path);
}

function accessor(obj,key,get,set) {
  const d = Object.getOwnPropertyDescriptor(obj,key);
  assert.ok(d && d.enumerable && d.configurable && !("value" in d),path);
  for (const [name,enabled,arity] of [["get",get,0],["set",set,1]]) {
    const f=d[name];
    if (!enabled) { assert.equal(f,undefined,path);continue; }
    assert.equal(typeof f,"function",path);
    assert.equal(Object.hasOwn(f,"prototype"),false,path);
    assert.equal(f.name,name+" "+(typeof key==="symbol" ? "["+key.description+"]" : key),path);
    assert.equal(f.length,arity,path);
  }
}

function finalState(ctx,mode,changed) {
  published(ctx,mode);
  assert.equal(ctx.code,code,path);
  assert.equal(ctx.a,4,path);
  assert.equal(ctx.log,"abcde",path);
  assert.equal(ctx.f1,"abc",path);
  assert.equal(ctx.f2,3,path);
  assert.equal(ctx.i,1000,path);
  assert.equal(ctx.expr.description,"hey",path);
  assert.equal(Symbol.keyFor(ctx.expr),undefined,path);
  assert.equal(new Set([ctx.expr,ctx.unique_sym,ctx.registered_sym]).size,3,path);
  assert.equal(ctx.next.done,true,path);
  data(ctx.next.value,"hello",2);
  data(ctx.next.value,"world",3);
  const parent=ctx.Object.prototype;
  const poison=Object.getOwnPropertyDescriptor(parent,"x");
  assert.equal(poison.enumerable,false,path);
  assert.equal(poison.configurable,false,path);
  for (const f of [poison.get,poison.set]) {
    assert.equal(typeof f,"function",path);
    assert.equal(f.length,1,path);
  }
  assert.equal(Object.getPrototypeOf(ctx.obj),parent,path);
  const key = changed ? "[x]" : "x";
  assert.deepEqual(Reflect.ownKeys(ctx.obj),["4","hey",key],path);
  accessor(ctx.obj,"hey",true,false);
  accessor(ctx.obj,"4",true,false);
  accessor(ctx.obj,key,false,true);
  assert.equal(Object.hasOwn(ctx.obj,"x"),!changed,path);
}

function prepare(ctx,mode,source,changed) {
  const spellings=Array.from(source.matchAll(/^syntaxError\((?:"([^"\\\r\n]*)"|'([^'\\\r\n]*)')\);/gm),m=>m[1]??m[2]);
  assert.equal(spellings.length,50,path);
  const parent=ctx.Object.prototype;
  const rx=ctx.RegExp.prototype;
  const read=Object.getOwnPropertyDescriptor(rx,"source");
  const flags=Object.getOwnPropertyDescriptor(rx,"flags").get;
  const generator = new Script("Object.getPrototypeOf((function*(){}).prototype)")
    .runInContext(ctx,{timeout:1000});
  const errors=new Set(), results=new Set();
  let at=0, step=0, done=0, functions=0, parsed=0, pulls=0, values=0, reads=0;
  let pending, failure;
  const finish=observeClassThrows(ctx,path,
    [ctx.ReferenceError,ctx.ReferenceError,...Array(51).fill(ctx.SyntaxError)],(callback,i)=>{
      assert.equal(callback.length,0,path);
      assert.equal(step++,i,path);
      assert.equal(pending,undefined,path);
      if (i<2) {
        assert.equal(at,0,path);
        assert.equal("field1" in ctx,false,path);
        return;
      }
      assert.equal(at,i<17?11:i<25?32:1049,path);
      assert.equal(functions+parsed,i-2,path);
      pending=i===16?"JSON":"Function";
    });

  // Dynamically executed Function arguments are inspected after the
  // digest check. Every one must fail during creation in this realm.
  function shouldReject(kind,fn,receiver,args) {
    assert.equal(pending,kind,path);
    pending=undefined;
    assert.equal(args.length,1,path);
    if (kind==="JSON") {
      assert.equal(parsed++,0,path);
      assert.equal(receiver,ctx.JSON,path);
      assert.equal(args[0],'{["a"]:4}',path);
    } else assert.equal(args[0],spellings[functions++],path);
    try { Reflect.apply(fn,receiver,args); }
    catch (e) {
      assert.equal(Object.getPrototypeOf(e),ctx.SyntaxError.prototype,path);
      assert.ok(!errors.has(e),path);
      errors.add(e);
      throw e;
    }
    assert.fail(path);
  }
  ctx.Function=new Proxy(ctx.Function,{
    apply(fn,self,args){return shouldReject("Function",fn,self,args);},
    construct(){assert.fail(path);}
  });
  ctx.JSON.parse=new Proxy(ctx.JSON.parse,{
    apply(fn,self,args){return shouldReject("JSON",fn,self,args);}
  });
  Object.defineProperty(rx,"source",{...read,get:new Proxy(read.get,{
    apply(fn,self,args) {
      assert.equal(reads++,0,path);
      assert.equal(at,1054,path);
      assert.equal(ctx.a,4,path);
      assert.equal(args.length,0,path);
      assert.equal(Object.getPrototypeOf(self),rx,path);
      assert.equal(Reflect.apply(flags,self,[]),"",path);
      const actual=Reflect.apply(fn,self,args);
      assert.equal(actual,"x",path);
      return changed?"[x]":actual;
    }
  })});
  generator.next=new Proxy(generator.next,{
    apply(fn,self,args) {
      const i=pulls++;
      assert.equal(at,1042+i*2,path);
      assert.equal(self,ctx.it,path);
      assert.equal(Object.getPrototypeOf(self),ctx.g.prototype,path);
      assert.deepEqual([...args],[[],["hello"],["world"]][i],path);
      const v=Reflect.apply(fn,self,args);
      assert.ok(!results.has(v),path);
      results.add(v);
      data(v,"done",i===2);
      if(i<2) data(v,"value",i+1);
      else {
        assert.deepEqual(Reflect.ownKeys(v.value),["hello","world"],path);
        data(v.value,"hello",2);
        data(v.value,"world",3);
      }
      return v;
    }
  });
  ctx.assertThrowsValue=new Proxy(ctx.assertThrowsValue,{
    apply(fn,self,args) {
      const i=values++;
      assert.equal(at,throwSites[i],path);
      assert.equal(args.length,2,path);
      assert.equal(args[1],[2,4,3][i],path);
      let attempts=0;
      const body=new Proxy(args[0],{
        apply(callback,receiver,xs) {
          assert.equal(attempts++,0,path);
          assert.equal(receiver,undefined,path);
          assert.equal(xs.length,0,path);
          try { Reflect.apply(callback,receiver,xs); }
          catch (e) {
            assert.equal(e,i===2&&changed?"FAIL":args[1],path);
            throw e;
          }
          assert.fail(path);
        }
      });
      try { return Reflect.apply(fn,self,[body,args[1]]); }
      finally {
        assert.equal(attempts,1,path);
        assert.equal(at,throwSites[i]+1,path);
      }
    }
  });
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      const i=at++;
      const last=i===1056&&changed;
      assert.ok(i<expected.length,path);
      assert.equal(args.length,throwSites.includes(i)?3:2,path);
      assert.equal(args[2],undefined,path);
      assert.equal(args[0],last?"FAIL":expected[i],path);
      assert.equal(args[1],expected[i],path);
      if(i===0) published(ctx,mode);
      if(i===4) assert.equal(ctx.f2,3,path);
      if(i===8) {
        assert.equal(ctx.i,3,path);
        for(const n of [1,2,3]) data(ctx.a,"foo"+n,n);
      }
      if(i===11) data(ctx.a,"b",4);
      if(i>=15&&i<19) data(ctx.a,"x",expected[i]);
      if(i===19) {
        assert.equal(Symbol.keyFor(ctx.unique_sym),undefined,path);
        assert.equal(Symbol.keyFor(ctx.registered_sym),"2",path);
        assert.deepEqual(Reflect.ownKeys(ctx.a),[ctx.unique_sym,ctx.registered_sym],path);
      }
      if(i===21) {
        assert.equal(ctx.a.length,3,path);
        assert.equal(new Set(ctx.a).size,3,path);
        for(const n of [0,1,2]) data(ctx.a[n],"foo"+n,n);
      }
      if(i===24||i===32) {
        assert.equal(Object.getPrototypeOf(ctx.a),parent,path);
        assert.equal(Array.isArray(ctx.a),false,path);
        assert.equal(Object.hasOwn(ctx.a,"length"),false,path);
        for(const n of dense) data(ctx.a,n,n);
        if(i===32) data(ctx.a,3000,2999);
      }
      if(i===41) {
        assert.equal(ctx.code,code,path);
        assert.deepEqual(Reflect.ownKeys(ctx.obj),keys,path);
      }
      if(i>=41&&i<1042) data(ctx.obj,keys[i-41],"ok");
      if(i===1049) accessor(ctx.a,"hey",true,true);
      if(i===1051) accessor(ctx.a,ctx.expr,true,true);
      if(i===1053) {
        assert.deepEqual(Reflect.ownKeys(ctx.obj),["a","ab","abc","abcde"],path);
        data(ctx.obj,"a","a");
        data(ctx.obj,"abc","abcd");
        accessor(ctx.obj,"ab",true,false);
        accessor(ctx.obj,"abcde",false,true);
      }
      let output;
      try { output=Reflect.apply(fn,self,args); }
      catch (e) {
        assert.equal(last,true,path);
        assert.equal(Object.getPrototypeOf(e),ctx.Test262Error.prototype,path);
        failure=e;
        throw e;
      }
      assert.equal(output,undefined,path);
      done++;
      return output;
    }
  });
  return (abrupt,error)=>{
    finish();
    assert.equal(step,53,path);
    assert.equal(functions,50,path);
    assert.equal(parsed,1,path);
    assert.equal(pending,undefined,path);
    assert.equal(errors.size,51,path);
    assert.equal(pulls,3,path);
    assert.equal(results.size,3,path);
    assert.equal(values,3,path);
    assert.equal(reads,1,path);
    assert.equal(at,1057,path);
    assert.equal(done,changed?1056:1057,path);
    assert.equal(abrupt,changed,path);
    if(changed) assert.ok(failure,path);
    assert.equal(error,failure,path);
  };
}

function run(mode,source,codeByName,probe,changed) {
  const ctx=scriptContext({codeGeneration:{strings:true,wasm:false}});
  for(const [name,helper] of codeByName)
    new Script(helper,{filename:name}).runInContext(ctx,{timeout:1000});
  const check=probe?prepare(ctx,mode,source,changed):undefined;
  const script=new Script((mode==="strict"?'"use strict";\n':"")+source,{filename:path});
  let abrupt=false,error,result;
  try { result=script.runInContext(ctx,{timeout:1000}); }
  catch (e) {
    if(!changed) throw e;
    abrupt=true;
    error=e;
  }
  assert.equal(result,undefined,path);
  check?.(abrupt,error);
  finalState(ctx,mode,changed);
}

export function observeSmClassNames(selection,harness) {
  if(!selection.length) return 0;
  assert.equal(selection.length,1,path);
  const [{row,profile,source}]=selection;
  validateSmClassNames(row,profile);
  assert.equal(typeof source,"string",path);
  assert.equal(sha256(source),digest,path);
  const codeByName=new Map();
  for(const [name,hash] of helpers) {
    const text=harness.get(name);
    assert.equal(typeof text,"string",path);
    assert.equal(sha256(text),hash,path);
    codeByName.set(name,text);
  }
  for(const mode of row.modes) {
    run(mode,source,codeByName,false,false);
    run(mode,source,codeByName,true,false);
    run(mode,source,codeByName,true,true);
  }
  return row.modes.length;
}
