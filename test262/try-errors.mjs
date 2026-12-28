import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/S12.14_A19_T1.js",{"sha256":"d72f4131cb395fac3854d4e239c911d2b352b3cf59aa89db01454371e0d1b7e5","kind":"plain"}],
  ["test/language/statements/try/S12.14_A19_T2.js",{"sha256":"db80f45664eea902d5f1fd7980418ff223c2dd150c3770b03a718264229d24d6","kind":"cleanup"}],
]);


const sequence=[
  ["Error",false,["hello"],"Error: hello"],
  ["Error",true,["hello"],"Error: hello"],
  ["EvalError",false,[1],"EvalError: 1"],
  ["RangeError",false,[1],"RangeError: 1"],
  ["ReferenceError",false,[1],"ReferenceError: 1"],
  ["TypeError",false,[1],"TypeError: 1"],
  ["URIError",false,["message","fileName","1"],"URIError: message"],
];

function watch(ctx,path,construct) {
  const constructors=new Map();
  for(const [name] of sequence) {
    if(!constructors.has(name))
      constructors.set(name,new Script(name).runInContext(ctx,{timeout:1000}));
  }
  const seen=new Set();
  let pending,calls=0;
  if(construct) {
    for(const [name,target] of constructors) {
      function make(args,useNew,create) {
        assert.equal(pending,undefined,path);
        const [type,expectedNew,params]=sequence[calls];
        assert.equal(type,name,path);
        assert.equal(useNew,expectedNew,path);
        assert.equal(args.length,params.length,path);
        for(let i=0;i<args.length;i++) assert.equal(args[i],params[i],path);
        pending=create();
        return pending;
      }
      ctx[name]=new Proxy(target,{
        apply(fn,receiver,args) { return make(args,false,()=>Reflect.apply(fn,receiver,args)); },
        construct(fn,args,newTarget) { return make(args,true,()=>Reflect.construct(fn,args,newTarget)); }
      });
    }
  }
  const proto=constructors.get("Error").prototype;
  proto.toString=new Proxy(proto.toString,{
    apply(fn,object,args) {
      assert.ok(calls<sequence.length,path);
      const [kind,,params,want]=sequence[calls++];
      if (construct) {
        assert.equal(object,pending,path);
        pending=undefined;
      }
      assert.equal(seen.has(object),false,path);
      seen.add(object);
      assert.equal(args.length,0,path);
      assert.equal(Object.getPrototypeOf(object),constructors.get(kind).prototype,path);
      assert.equal(Object.hasOwn(object,"name"),false,path);
      assert.equal(Object.hasOwn(object,"cause"),false,path);
      const d=Object.getOwnPropertyDescriptor(object,"message");
      assert.ok(d.writable&&!d.enumerable&&d.configurable,path);
      assert.equal(d.value,String(params[0]),path);
      const value=Reflect.apply(fn,object,args);
      assert.equal(value,want,path);
      return value;
    }
  });
  return ()=>{
    assert.equal(pending,undefined,path);
    assert.equal(calls,sequence.length,path);
    assert.equal(seen.size,sequence.length,path);
  };
}

export const observer=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  const {path}=row,names=["fin","c3","c6","e"];
  for(const name of names) assert.equal(name in ctx,false,path);
  const checked=watch(ctx,path,false),passed=noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    checked();
    passed();
    const cleanup=spec.kind==="cleanup";
    // Only the version without finally declares c6.
    const bound=new Map([["c3",0],cleanup ? ["fin",1] : ["c6",0]]);
    bindings(ctx,path,names,bound);
    instrument(row,mode,spec,source,other=>{
      const checkedAgain=watch(other,path,true),events=[];
      for(let n=1;n<=sequence.length;n++) {
        if(cleanup) events.push(["set","fin",0]);
        if(n===3||(!cleanup&&n===6)) events.push(["set","c"+n,0]);
        if(cleanup) events.push(["set","fin",1],["get","fin",1]);
      }
      const count=counters(other,path,bound.keys(),events);
      return done=>{
        assert.equal(done,undefined,path);
        count();
        checkedAgain();
      };
    });
  };
});
