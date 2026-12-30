import assert from "node:assert/strict";

const site="test/intl402/DisplayNames/options-random-properties-unchecked.js";
export const intlDisplayExtraSite=path=>path===site;
export function intlDisplayExtraMetadata(row,profile) {
  assert.equal(row.path,site);
  assert.equal(row.sha256,"b4c657d39def5ecc347ac146d1994b6ee09ac33dd55f36c8fcf4637e479b0fd8",site);
  assert.equal(profile,"intlDisplayExtra",site);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.DisplayNames"],[],["assert.js","sta.js"],["sloppy","strict"]],site);
}

export function traceIntlDisplayExtra(ctx,script,path) {
  assert.equal(path,site);
  const extras=["fallBack","localematcher","locale-matcher","Type"];
  const expected=["localeMatcher","style","type","fallback","languageDisplay"];
  const definitions=[], getters=new Set(), visited=[], undo=[];
  let options, instance, stage="define";
  const ctor=ctx.Intl.DisplayNames, proto=ctor.prototype;
  function hook(obj,k,hooks) {
    const d=Object.getOwnPropertyDescriptor(obj,k);
    assert.equal(typeof d?.value,"function",path);
    Object.defineProperty(obj,k,{...d,value:new Proxy(d.value,hooks)});
    undo.unshift(()=>Object.defineProperty(obj,k,d));
  }
  try {
    hook(ctx.Object,"defineProperty",{
      apply(fn,self,args) {
        assert.equal(stage,"define",path);
        const [bag,k,d]=args;
        assert.equal(args.length,3,path);
        if(!options) options=bag;
        assert.equal(bag,options,path);
        assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
        assert.equal(k,extras[definitions.length],path);
        assert.ok(!Object.hasOwn(bag,k),path);
        assert.deepEqual(Reflect.ownKeys(d),["get"],path);
        assert.equal(typeof d.get,"function",path);
        assert.ok(!getters.has(d.get),path);
        getters.add(d.get);
        const value=Reflect.apply(fn,self,args);
        assert.equal(value,bag,path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(value,k),
          {get:d.get,set:undefined,configurable:false,enumerable:false},path);
        definitions.push(k);
        return value;
      }
    });
    hook(ctx.Intl,"DisplayNames",{
      construct(fn,args,target) {
        assert.equal(stage,"define",path);
        assert.equal(target,ctx.Intl.DisplayNames,path);
        assert.deepEqual(definitions,extras,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],"en",path);
        assert.equal(args[1],options,path);
        assert.deepEqual(Reflect.ownKeys(options),["type",...extras],path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(options,"type"),
          {value:"language",writable:true,enumerable:true,configurable:true},path);
        const traced=new Proxy(options,{
          get(obj,k,r) {
            assert.equal(k,expected[visited.length],path);
            visited.push(k);
            return Reflect.get(obj,k,r);
          }
        });
        instance=Reflect.construct(fn,[args[0],traced],target);
        assert.deepEqual(visited,expected,path);
        assert.equal(Object.getPrototypeOf(instance),proto,path);
        stage="instance";
        return instance;
      },
      get(fn,k,r) {
        const method=Reflect.get(fn,k,r);
        if(k!==ctx.Symbol.hasInstance) return method;
        return new Proxy(method,{
          apply(native,self,args) {
            assert.equal(stage,"instance",path);
            assert.equal(self,ctx.Intl.DisplayNames,path);
            assert.equal(args.length,1,path);
            assert.equal(args[0],instance,path);
            const result=Reflect.apply(native,self,args);
            assert.equal(result,true,path);
            stage="assert";
            return result;
          }
        });
      }
    });
    hook(ctx.Object,"getPrototypeOf",{
      apply(fn,self,args) {
        assert.equal(stage,"parent",path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],instance,path);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,proto,path);
        stage="same";
        return result;
      }
    });
    hook(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(stage,"same",path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],proto,path);
        assert.equal(args[1],proto,path);
        stage="done";
        return Reflect.apply(fn,self,args);
      }
    });
    hook(ctx,"assert",{
      apply(fn,self,args) {
        assert.equal(stage,"assert",path);
        assert.deepEqual(Array.from(args),[true],path);
        stage="parent";
        return Reflect.apply(fn,self,args);
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:2300}),undefined,path);
    assert.equal(stage,"done",path);
    assert.equal(ctx.obj,instance,path);
    assert.equal(ctx.options,options,path);
    return visited.length;
  } finally {
    for(const restore of undo) restore();
  }
}
