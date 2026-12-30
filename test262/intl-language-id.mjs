import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/Locale/constructor-apply-options-canonicalizes-twice.js",{
    kind:"territory",n:1,sha256:"aa542114d28bfdc89fe10ac51cde78837a8392ef1d52ecf47cbfcd9a5dec2fbb"
  }],
  ["test/intl402/Locale/constructor-options-language-valid-undefined.js",{
    kind:"langUnset",n:3,sha256:"5b477146b9f9e57bce4d2fd67c4db4c05b1c17dfc58b3c06b8a52a96806dc8d0"
  }],
  ["test/intl402/Locale/constructor-options-language-valid.js",{
    kind:"language",n:15,sha256:"b770d910f1c14445d8ef0d2c8981baffce6f20920181edd8dda506c4c4f25959"
  }],
  ["test/intl402/Locale/constructor-options-region-valid.js",{
    kind:"region",n:16,sha256:"1d138f46632f20db49f2e6b96a2ca66cfc814d35ea94d5e93e6d6c50e8059f2d"
  }],
  ["test/intl402/Locale/constructor-options-script-valid-undefined.js",{
    kind:"scriptUnset",n:3,sha256:"b30b5327784549c4da668e2b85b58f73f94c52af0af43a3e071c65f26d0985c7"
  }],
  ["test/intl402/Locale/constructor-options-script-valid.js",{
    kind:"script",n:15,sha256:"e1c6b51bbf0884107f995194cd9a8458b8959e809f89b8a240d269cd2eb4203e"
  }]
]);

export const intlLanguageIdSite=path=>files.has(path);

export function intlLanguageIdMetadata(row,profile) {
  const {path}=row,entry=files.get(path);
  assert.ok(entry,path);
  assert.equal(profile,"intlLanguageId",path);
  assert.equal(row.sha256,entry.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const custom=Symbol("custom toString");
function sequence(kind) {
  const out=[];
  function row(field,tag,input,result,hook) {
    out.push({field,tag,input,result,hook,early:tag==="en-els"});
  }
  switch(kind) {
    case "territory": row("language","und-Armn-SU","ru","ru-Armn-AM"); break;
    case "langUnset":
      for(const tag of ["en","en-US","en-els"])
        row("language",tag,undefined,tag==="en-els"?null:tag);
      break;
    case "scriptUnset":
      for(const tag of ["en","en-DK","en-Cyrl"]) row("script",tag,undefined,tag);
      break;
    case "language":
      for(const x of [custom,null,"zh-cmn","ZH-CMN","abcd"])
        for(const tag of ["en","en-US","en-els"]) row("language",tag,x,
          x===custom&&tag!=="en-els"?"de"+tag.slice(2):null,"de");
      break;
    case "region":
      for(const x of [undefined,"FR","554",554])
        for(const ext of ["","-u-ca-gregory"]) for(const tag of ["en","en-US"]) {
          const next=x===undefined?tag:x==="FR"?"en-FR":"en-NZ";
          row("region",tag+ext,x,next+ext);
        }
      break;
    case "script":
      for(const x of [null,"bali","Bali","bALI",custom])
        for(const tag of ["en","en-DK","en-Cyrl"]) {
          const script=x===null?"Null":x===custom?"Brai":"Bali";
          row("script",tag,x,"en-"+script+(tag==="en-DK"?"-DK":""),"Brai");
        }
      break;
    default: assert.fail(kind);
  }
  return out;
}

export function preflightIntlLanguageId(ctx,path) {
  const {kind,n}=files.get(path);
  assert.equal(typeof ctx.Intl.Locale.prototype.toString,"function",path);
  assert.equal(typeof ctx.RangeError,"function",path);
  assert.equal(sequence(kind).length,n,path);
  return n;
}

export function traceIntlLanguageId(ctx,script,path) {
  const {kind,n}=files.get(path),steps=sequence(kind);
  const undo=[],hooks=[],options=new Set(),receivers=new Set(),errors=new Set();
  const proto=ctx.Intl.Locale.prototype,range=ctx.RangeError.prototype;
  let index=0,phase="start",customOption,holder,instance,read=false;
  function patch(obj,key,handler) {
    const desc=Object.getOwnPropertyDescriptor(obj,key);
    Object.defineProperty(obj,key,{...desc,value:new Proxy(desc.value,handler)});
    undo.unshift(()=>Object.defineProperty(obj,key,desc));
  }
  function validateValue(step,value) {
    if(step.input!==custom) return assert.equal(value,step.input,path);
    if(customOption!==undefined) return assert.equal(value,customOption,path);
    customOption=value;
    assert.equal(Object.getPrototypeOf(customOption),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(customOption),["toString"],path);
    patch(customOption,"toString",{
      apply(fn,self,args) {
        assert.equal(self,customOption,path);
        assert.equal(args.length,0,path);
        assert.ok(phase==="label" || (phase==="construct"&&read),path);
        hooks.push([index,phase]);
        const value=Reflect.apply(fn,self,args);
        assert.equal(value,steps[index].hook,path);
        return value;
      }
    });
  }
  try {
    patch(ctx.Intl,"Locale",{
      construct(fn,args,target) {
        const step=steps[index];
        assert.ok(step,path);
        assert.equal(phase,step.result===null?"throws":"start",path);
        assert.equal(target,ctx.Intl.Locale,path);
        assert.equal(args.length,2,path);
        const [tag,bag]=args;
        assert.equal(tag,step.tag,path);
        assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(bag),[step.field],path);
        if(kind==="region"&&index%4!==0) assert.equal(bag,holder,path);
        else {
          assert.ok(!options.has(bag),path);
          options.add(bag);
          holder=bag;
        }
        validateValue(step,Object.getOwnPropertyDescriptor(bag,step.field).value);
        phase="construct";
        read=false;
        const watched=new Proxy(bag,{
          get(o,k,r) {
            assert.ok(!step.early,path+": option read before malformed tag failure");
            if(k===step.field) {
              assert.equal(read,false,path);
              read=true;
            }
            return Reflect.get(o,k,r);
          }
        });
        try { instance=Reflect.construct(fn,[tag,watched],fn); }
        catch(e) {
          assert.equal(step.result,null,path);
          assert.equal(read,!step.early,path);
          assert.equal(Object.getPrototypeOf(e),range,path);
          assert.ok(!errors.has(e),path);
          errors.add(e);
          phase="caught";
          throw e;
        }
        assert.notEqual(step.result,null,path);
        assert.equal(read,true,path);
        assert.equal(Object.getPrototypeOf(instance),proto,path);
        assert.ok(!receivers.has(instance),path);
        receivers.add(instance);
        phase="method";
        return instance;
      }
    });
    patch(proto,"toString",{
      apply(fn,self,args) {
        assert.equal(phase,"method",path);
        assert.equal(self,instance,path);
        assert.equal(args.length,0,path);
        const label=Reflect.apply(fn,self,args);
        assert.equal(label,steps[index].result,path);
        phase="label";
        return label;
      }
    });
    patch(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"label",path);
        assert.equal(self,ctx.assert,path);
        assert.equal(args.length,kind==="territory"?2:3,path);
        const step=steps[index];
        assert.equal(args[0],step.result,path);
        assert.equal(args[1],step.result,path);
        if(args.length===3) {
          assert.ok(args[2].includes(step.tag),path);
          assert.ok(args[2].includes(step.result),path);
        }
        const v=Reflect.apply(fn,self,args);
        ++index;
        phase="start";
        return v;
      }
    });
    patch(ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(phase,"start",path);
        assert.equal(self,ctx.assert,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],ctx.RangeError,path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(steps[index].result,null,path);
        phase="throws";
        const v=Reflect.apply(fn,self,args);
        assert.equal(phase,"caught",path);
        ++index;
        phase="start";
        return v;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:2400}),undefined,path);
    assert.equal(index,n,path);
    assert.equal(phase,"start",path);
    const rejected=steps.filter(s=>s.result===null).length;
    assert.equal(errors.size,rejected,path);
    assert.equal(receivers.size,n-rejected,path);
    assert.deepEqual(hooks,steps.flatMap((s,i)=>
      s.input===custom&&!s.early?[[i,"construct"],[i,"label"]]:[]),path);
    return index;
  } finally { for(const restore of undo) restore(); }
}
