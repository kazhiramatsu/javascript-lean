import assert from "node:assert/strict";

const files = new Map([
  ["test/intl402/NumberFormat/constructor-locales-get-tostring.js","4b72a09e2464680a6fdfe3c5b73153613a773b3968b83e226a3834ca70d4ae1e"],
  ["test/intl402/NumberFormat/constructor-locales-hasproperty.js","20986a5de4a280eb5cf304a93fc9805042d8d137983e6ad55671bde93411ac4b"]
]);
export const intlLocaleTrapsSite = path => files.has(path);
export function intlLocaleTrapsMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlLocaleTraps",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const values = {length:8,1:"en-US",3:"de-DE",5:"en-IN",7:"en-GB"};
const original = Object.keys(values);
const kinds = {
  get:["length","1","3","5","7"],
  has:["0","1","2","3","4","5","6","7"],
};

export function traceIntlLocaleTraps(ctx,script,path) {
  assert.ok(files.has(path),path);
  const getter=path.endsWith("-get-tostring.js"), kind=getter?"get":"has";
  const order=kinds[kind], undo=[];
  let target, handler, proxy, log, keys, inCall;
  let constructs=0, callbacks=0, checks=0, comparing=0, count=0;
  const hook=(obj,key,handler)=>{
    const d=Object.getOwnPropertyDescriptor(obj,key);
    assert.equal(typeof d?.value,"function",path);
    Object.defineProperty(obj,key,{...d,value:new Proxy(d.value,handler)});
    undo.unshift(()=>Object.defineProperty(obj,key,d));
  };
  function input(o) {
    assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(o),original,path);
    for (const key of original)
      assert.deepEqual(Object.getOwnPropertyDescriptor(o,key),{
        value:values[key],writable:true,configurable:true,enumerable:true
      },path);
    for (const i of [0,2,4,6]) assert.equal(i in o,false,path);
  }
  function expected(k) { return getter ? values[k] : Object.hasOwn(values,k); }
  try {
    if (getter) {
      hook(ctx.Object,"keys",{apply(fn,self,args) {
        assert.equal(keys,undefined,path);
        assert.equal(self,ctx.Object,path);
        assert.equal(args.length,1,path);
        target=args[0];
        input(target);
        keys=Reflect.apply(fn,self,args);
        assert.deepEqual(Array.from(keys),original,path);
        return keys;
      }});
      hook(ctx.Array.prototype,"indexOf",{apply(fn,self,args) {
        if (log!==undefined && self===log) {
          assert.equal(constructs,1,path);
          assert.equal(args.length,1,path);
          assert.equal(args[0],original[checks],path);
          const result=Reflect.apply(fn,self,args);
          assert.equal(result,order.indexOf(original[checks++]),path);
          return result;
        }
        return Reflect.apply(fn,self,args);
      }});
      hook(ctx,"assert",{apply(fn,self,args) {
        assert.equal(args.length,1,path);
        assert.equal(args[0],true,path);
        assert.equal(++comparing,checks,path);
        return Reflect.apply(fn,self,args);
      }});
    } else {
      hook(ctx.assert,"sameValue",{apply(fn,self,args) {
        assert.equal(constructs,1,path);
        assert.equal(args.length,2,path);
        const v=checks===0 ? 8 : order[checks-1];
        assert.equal(args[0],v,path);
        assert.equal(args[1],v,path);
        checks++;
        return Reflect.apply(fn,self,args);
      }});
    }
    hook(ctx,"Proxy",{construct(fn,args,ctor) {
      assert.equal(ctor,ctx.Proxy,path);
      assert.equal(proxy,undefined,path);
      assert.equal(args.length,2,path);
      if (getter) assert.equal(args[0],target,path);
      target=args[0];
      handler=args[1];
      input(target);
      assert.equal(Object.getPrototypeOf(handler),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(handler),[kind],path);
      hook(handler,kind,{apply(trap,receiver,argv) {
        assert.equal(inCall,undefined,path);
        assert.equal(constructs,0,path);
        assert.equal(count,1,path);
        assert.equal(receiver,handler,path);
        assert.equal(argv.length,getter?3:2,path);
        assert.equal(argv[0],target,path);
        assert.equal(argv[1],order[callbacks],path);
        if (getter) assert.equal(argv[2],proxy,path);
        inCall={argv,push:false,delegated:false};
        const value=Reflect.apply(trap,receiver,argv);
        assert.ok(inCall.push && inCall.delegated,path);
        assert.equal(value,expected(argv[1]),path);
        callbacks++;
        inCall=undefined;
        return value;
      }});
      proxy=Reflect.construct(fn,args,ctor);
      return proxy;
    }});
    hook(ctx.Array.prototype,"push",{apply(fn,self,args) {
      if (!inCall) return Reflect.apply(fn,self,args);
      assert.equal(inCall.push,false,path);
      assert.equal(inCall.delegated,false,path);
      log ??= self;
      assert.equal(Array.isArray(log),true,path);
      assert.equal(Object.getPrototypeOf(log),ctx.Array.prototype,path);
      assert.equal(self,log,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],order[callbacks],path);
      assert.equal(log.length,callbacks,path);
      const n=Reflect.apply(fn,self,args);
      assert.equal(n,callbacks+1,path);
      assert.deepEqual(Array.from(log),order.slice(0,n),path);
      inCall.push=true;
      return n;
    }});
    hook(ctx.Reflect,kind,{apply(fn,self,args) {
      assert.ok(inCall?.push,path);
      assert.equal(inCall.delegated,false,path);
      inCall.delegated=true;
      assert.equal(self,ctx.Reflect,path);
      assert.equal(args.length,inCall.argv.length,path);
      for (let i=0;i<args.length;i++) assert.equal(args[i],inCall.argv[i],path);
      const result=Reflect.apply(fn,self,args);
      assert.equal(result,expected(args[1]),path);
      return result;
    }});
    hook(ctx.Intl,"NumberFormat",{construct(fn,args,ctor) {
      assert.equal(count++,0,path);
      assert.equal(ctor,ctx.Intl.NumberFormat,path);
      assert.equal(args.length,1,path);
      assert.ok(proxy,path);
      assert.equal(args[0],proxy,path);
      const nf=Reflect.construct(fn,args,ctor);
      assert.equal(Object.getPrototypeOf(nf),fn.prototype,path);
      assert.equal(callbacks,order.length,path);
      assert.deepEqual(Array.from(log),order,path);
      input(target);
      constructs++;
      return nf;
    }});
    assert.equal(script.runInContext(ctx,{timeout:2100}),undefined,path);
    assert.equal(constructs,1,path);
    assert.equal(checks,getter?5:9,path);
    assert.equal(comparing,getter?5:0,path);
    assert.equal(callbacks,order.length,path);
    return callbacks;
  } finally {
    for (const restore of undo) restore();
  }
}
