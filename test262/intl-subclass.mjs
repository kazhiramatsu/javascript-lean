import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/ListFormat/constructor/constructor/subclassing.js",{
    service:"ListFormat",features:["Intl.ListFormat"],sha256:"7816cf9c48b75a7c514186dc34643526dac6c094643cd0f5bd7c0872b619e4c7"
  }],
  ["test/intl402/Locale/subclassing.js",{
    service:"Locale",features:["Intl.Locale"],sha256:"8fcd38fa11710ee9f989e20073c352c2c2b916c0b50cea078a6b56c1addb146c"
  }],
  ["test/intl402/RelativeTimeFormat/constructor/constructor/subclassing.js",{
    service:"RelativeTimeFormat",features:["Intl.RelativeTimeFormat"],sha256:"fc59f651ef022c51631c4fe675f9be48f4c594096e29f04573b7f9d8d98e2c7f"
  }],
  ["test/intl402/Segmenter/constructor/constructor/subclassing.js",{
    service:"Segmenter",features:["Intl.Segmenter"],sha256:"fd706c9f2cd2b33b78e28dfd9c6ea04a2ce56d0ba8358c5ad4a08374b4684ec8"
  }],
]);

export const intlSubclassSite = path => files.has(path);
export const subclassData = path => plan(path).service !== "Locale";

function plan(path) {
  const p=files.get(path);
  assert.ok(p,path);
  return p;
}

export function intlSubclassMetadata(row,profile) {
  const {path}=row,p=plan(path),arrays=p.service==="Segmenter";
  const includes=arrays?["compareArray.js"]:[];
  assert.equal(profile,arrays?"intlSubclassCompare":"intlSubclass",path);
  assert.equal(row.sha256,p.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],p.features,includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

export function preflightIntlSubclass(ctx,path) {
  const {service}=plan(path),C=ctx.Intl[service];
  assert.equal(typeof C,"function",path);
  assert.equal(Reflect.has(C.prototype,"isCustom"),false,path);
  return service==="Locale"?1:2;
}

const marker={value:true,writable:true,enumerable:true,configurable:true};
function segmentTrace(ctx,C,path,patch,seen) {
  const samples=new C("de").segment("Hello");
  const collection=Object.getPrototypeOf(samples);
  const iterator=Object.getPrototypeOf(samples[Symbol.iterator]());
  const active=new Map();
  patch(collection,Symbol.iterator,{
    apply(fn,self,args) {
      const row=seen.at(-1);
      assert.equal(row.source,self,path);
      assert.equal(row.iterator,undefined,path);
      assert.equal(args.length,0,path);
      const iter=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(iter),iterator,path);
      assert.ok(!active.has(iter),path);
      active.set(iter,row);
      row.iterator=iter;
      return iter;
    }
  });
  patch(iterator,"next",{
    apply(fn,self,args) {
      const row=active.get(self);
      assert.equal(row,seen.at(-1),path);
      assert.equal(row.done,false,path);
      assert.equal(args.length,0,path);
      const next=Reflect.apply(fn,self,args);
      if(next.done) {
        assert.equal(next.value,undefined,path);
        assert.equal(row.parts.join(""),"Hello",path);
        row.done=true;
      } else {
        const item=next.value;
        assert.equal(Object.getPrototypeOf(item),ctx.Object.prototype,path);
        assert.equal(item.input,"Hello",path);
        assert.equal(item.index,row.parts.join("").length,path);
        const d=Object.getOwnPropertyDescriptor(item,"segment");
        assert.ok(d && d.writable && d.enumerable && d.configurable,path);
        assert.ok(typeof d.value==="string" && d.value.length>0,path);
        row.parts.push(d.value);
      }
      return next;
    }
  });
}

export function traceIntlSubclass(ctx,script,path) {
  const {service}=plan(path),C=ctx.Intl[service];
  const arrays=service==="Segmenter",single=service==="Locale";
  const member=single?"toString":arrays?"segment":"format";
  const undo=[],seen=[],texts=[],objects=[];
  let custom,child,reference,array,via=false,calls=0,checks=0,compares=0,caught=0;
  function patch(owner,k,hooks) {
    const d=Object.getOwnPropertyDescriptor(owner,k);
    Object.defineProperty(owner,k,{...d,value:new Proxy(d.value,hooks)});
    undo.unshift(()=>Object.defineProperty(owner,k,d));
  }
  function properties() {
    if(!single) {
      assert.equal(Reflect.has(reference,"isCustom"),false,path);
      assert.equal(Object.getPrototypeOf(reference),C.prototype,path);
    }
    assert.deepEqual(Object.getOwnPropertyDescriptor(custom,"isCustom"),marker,path);
    assert.equal(Object.getPrototypeOf(custom),child.prototype,path);
    assert.equal(Object.getPrototypeOf(child),ctx.Intl[service],path);
    assert.equal(Object.getPrototypeOf(child.prototype),C.prototype,path);
  }
  try {
    if(arrays) segmentTrace(ctx,C,path,patch,seen);
    patch(ctx.Intl,service,{
      construct(fn,args,target) {
        const derived=single || objects.length!==0;
        assert.equal(args.length,derived?2:1,path);
        assert.equal(args[0],"de",path);
        if(derived) {
          assert.equal(child,undefined,path);
          assert.equal(args[1],undefined,path);
          child=target;
          assert.equal(Object.getPrototypeOf(child),ctx.Intl[service],path);
          assert.equal(Object.getPrototypeOf(child.prototype),C.prototype,path);
        } else assert.equal(target,ctx.Intl[service],path);
        const value=Reflect.construct(fn,args,target);
        assert.equal(Object.getPrototypeOf(value),target.prototype,path);
        assert.equal(Reflect.has(value,"isCustom"),false,path);
        assert.ok(!objects.includes(value),path);
        objects.push(value);
        if(derived) custom=value;
        else reference=value;
        return value;
      }
    });
    patch(C.prototype,member,{
      get(fn,k,self) {
        if(k==="call") {
          assert.equal(via,false,path);
          via=true;
        }
        return Reflect.get(fn,k,self);
      },
      apply(fn,self,args) {
        properties();
        assert.equal(self,single || calls%2===0?custom:reference,path);
        assert.equal(via,calls>=(single?1:2),path);
        via=false;
        if(service==="ListFormat") {
          assert.equal(args.length,1,path);
          assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
          array??=args[0];
          assert.equal(args[0],array,path);
          assert.deepEqual(Array.from(array),["foo","bar"],path);
        } else {
          assert.deepEqual(Array.from(args),single?[]:arrays?["Hello"]:[7,"day"],path);
        }
        const result=Reflect.apply(fn,self,args);
        if(arrays) {
          if(seen.length) assert.equal(seen.at(-1).done,true,path);
          assert.ok(!seen.some(r=>r.source===result),path);
          seen.push({source:result,parts:[],done:false});
        } else {
          assert.equal(typeof result,"string",path);
          if(single) assert.equal(result,"de",path);
          if(texts.length) assert.equal(result,texts[0],path);
          texts.push(result);
        }
        calls++;
        return result;
      }
    });
    patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        checks++;
        assert.equal(args.length,3,path);
        assert.equal(args[0],args[1],path);
        return Reflect.apply(fn,self,args);
      }
    });
    if(arrays) {
      patch(ctx.assert,"compareArray",{
        apply(fn,self,args) {
          assert.equal(seen.length,2*(compares+1),path);
          assert.equal(args.length,3,path);
          for(let i=0;i<2;i++) {
            const row=seen[compares*2+i];
            assert.equal(row.done,true,path);
            assert.deepEqual(row.parts,seen[0].parts,path);
            assert.deepEqual(Array.from(args[i]),row.parts,path);
          }
          compares++;
          return Reflect.apply(fn,self,args);
        }
      });
      patch(ctx.assert,"throws",{
        apply(fn,self,args) {
          assert.equal(args[0],ctx.TypeError,path);
          assert.equal(args.length,2,path);
          const test=new Proxy(args[1],{
            apply(body,that,list) {
              try { return Reflect.apply(body,that,list); }
              catch(e) {
                assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
                caught++;
                throw e;
              }
            }
          });
          return Reflect.apply(fn,self,[args[0],test]);
        }
      });
    }
    assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
    properties();
    assert.equal(objects.length,single?1:2,path);
    assert.equal(calls,single?2:4,path);
    assert.equal(checks,single?4:arrays?6:5,path);
    assert.equal(compares,arrays?2:0,path);
    assert.equal(caught,arrays?1:0,path);
    assert.equal(via,false,path);
    return objects.length;
  } finally {
    for(const f of undo) f();
  }
}
