import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/Locale/constructor-parse-twice.js",{kind:"parse",
    n:5,sha256:"b58a52d79f122804bfe7d3e12411b24ebc560612648624e0d59d9bcd9b0638d2"}],
  ["test/intl402/Locale/extensions-grandfathered.js",{kind:"full",
    n:4,sha256:"572ff551d3716e80ed586513534db0ab07035b0a71bdb9675ac8de5d024e6a5b"}],
  ["test/intl402/Locale/extensions-private.js",{kind:"private",
    n:1,sha256:"7c540380d8c1fc46aa5dcc9e0b36e1e26cdb6bf6ab263076496699b6bf2f095c"}],
  ["test/intl402/Locale/reject-duplicate-variants-in-tlang.js",{kind:"tlang",
    n:12,sha256:"dadef2c3aaf5a359afb5eddce81698d06eda340ac8352e01a907a6cd3ba3ddf6"}],
  ["test/intl402/Locale/reject-duplicate-variants.js",{kind:"base",
    n:12,sha256:"86625b8c1b5be435c61303914b7426402d60a9021e1ab278d343b33d9e12d097"}]
]);
export const intlLocaleOriginalSite=path=>files.has(path);
export function intlLocaleOriginalMetadata(row,profile) {
  const {path}=row,entry=files.get(path);
  assert.ok(entry,path);
  assert.equal(profile,"intlLocaleOriginal",path);
  assert.equal(row.sha256,entry.sha256,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function rows(kind) {
  const full=region=>({language:"fr",script:"Cyrl",region,numberingSystem:"latn"});
  const dated=region=>({region,calendar:"gregory"});
  switch(kind){
    case "parse":return [
      ["en-GB-oxendict",dated("US"),"en-US-oxendict-u-ca-gregory"],
      ["no-bok",dated("NO")],["no-bok",dated("SE")],
      ["no-bok-NO",dated("SE")],["no-bok-SE",dated("NO")]];
    case "full":return [
      ["cel-gaulish",full("FR"),"fr-Cyrl-FR-u-nu-latn"],
      ["art-lojban",full("ZZ"),"fr-Cyrl-ZZ-u-nu-latn"],
      ["i-default",full("DE")],["en-gb-oed",full("US")]];
    case "private":return [["x-default",full("DE")]];
    case "tlang":
    case "base":{
      const out=[];
      for(let insert=-1;insert<=2;insert++){
        for(let upper=-1;upper<2;upper++){
          const words=[0,1].map(i=>i===upper?"Emodeng":"emodeng");
          if(insert>=0) words.splice(insert,0,"variant");
          out.push([(kind==="tlang"?"de-t-en-":"en-")+words.join("-")]);
        }
      }
      return out;
    }
    default:assert.fail(kind);
  }
}

export function traceIntlLocaleOriginal(ctx,script,path) {
  const {kind,n}=files.get(path),cases=rows(kind),undo=[];
  const proto=ctx.Intl.Locale.prototype,objects=new Set(),errors=new Set();
  const duplicate=kind==="tlang"||kind==="base";
  let i=0,phase=duplicate?"typeof":"ready",instance,original,entries,read;
  assert.equal(cases.length,n,path);
  function patch(obj,key,handler,part="value"){
    const desc=Object.getOwnPropertyDescriptor(obj,key);
    Object.defineProperty(obj,key,{...desc,[part]:new Proxy(desc[part],handler)});
    undo.unshift(()=>Object.defineProperty(obj,key,desc));
  }
  function array(actual,expected){
    assert.equal(Object.getPrototypeOf(actual),ctx.Array.prototype,path);
    assert.deepEqual(Array.from(actual),expected,path);
  }
  function step(){assert.ok(i<n,path);i++;phase="ready";}
  try {
    patch(ctx.Intl,"Locale",{construct(fn,args,target){
      const [tag,params,expected]=cases[i],seen=[];
      assert.equal(phase,expected?"ready":"throws",path);
      assert.equal(target,ctx.Intl.Locale,path);
      assert.equal(args[0],tag,path);
      assert.equal(args.length,params?2:1,path);
      const inputs=[tag];
      if(params) {
        original=args[1];
        assert.equal(Object.getPrototypeOf(original),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(original),Reflect.ownKeys(params),path);
        assert.deepEqual({...original},params,path);
        inputs.push(new Proxy(original,{get(obj,key,self){
          assert.ok(expected,path+": property read before original tag was validated");
          if(Object.hasOwn(params,key)) seen.push(key);
          return Reflect.get(obj,key,self);
        }}));
      }
      phase="construct";
      try { instance=Reflect.construct(fn,inputs,target); }
      catch(e) {
        assert.equal(expected,undefined,path);
        assert.deepEqual(seen,[],path);
        assert.equal(Object.getPrototypeOf(e),ctx.RangeError.prototype,path);
        assert.equal(e.constructor,ctx.RangeError,path);
        assert.ok(!errors.has(e),path);
        errors.add(e);
        phase="caught";
        throw e;
      }
      assert.ok(expected,path);
      assert.deepEqual(seen,Object.keys(params),path);
      assert.equal(Object.getPrototypeOf(instance),proto,path);
      assert.ok(!objects.has(instance),path);
      objects.add(instance);
      phase="string";
      return instance;
    }});
    patch(ctx.assert,"throws",{apply(fn,self,args){
      assert.equal(phase,"ready",path);
      assert.equal(args[0],ctx.RangeError,path);
      assert.equal(typeof args[1],"function",path);
      assert.equal(args.length,duplicate?3:2,path);
      if(duplicate) assert.equal(args[2],'tag "' + cases[i][0] + '" must be considered structurally invalid',path);
      phase="throws";
      const value=Reflect.apply(fn,self,args);
      assert.equal(phase,"caught",path);
      step();
      return value;
    }});
    patch(proto,"toString",{apply(fn,self,args){
      assert.equal(phase,"string",path);
      assert.equal(self,instance,path);
      assert.equal(args.length,0,path);
      const tag=Reflect.apply(fn,self,args);
      assert.equal(tag,cases[i][2],path);
      phase="label";
      return tag;
    }});
    if(kind==="full") {
      patch(ctx.Object,"entries",{apply(fn,self,args){
        assert.equal(phase,"entries",path);
        assert.equal(self,ctx.Object,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],original,path);
        entries=Object.entries(cases[i][1]);
        const result=Reflect.apply(fn,self,args);
        assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,path);
        assert.equal(result.length,entries.length,path);
        entries.forEach((entry,k)=>array(result[k],entry));
        read=0;
        phase="field";
        return result;
      }});
      for(const key of Object.keys(cases[0][1])) patch(proto,key,{apply(fn,self,args) {
        assert.equal(phase,"field",path);
        assert.equal(self,instance,path);
        assert.equal(args.length,0,path);
        const value=Reflect.apply(fn,self,args);
        assert.deepEqual(entries[read],[key,value],path);
        phase="check";
        return value;
      }},"get");
    }
    patch(ctx.assert,"sameValue",{apply(fn,self,args){
      assert.equal(self,ctx.assert,path);
      const values=Array.from(args);
      switch(phase){
        case "typeof":assert.deepEqual(values,["function","function"],path);phase="ready";break;
        case "label":{
          const [tag,,expected]=cases[i],wanted=[expected,expected];
          if(kind==="parse") wanted.push('new Intl.Locale("'+tag+'", [object Object]).toString() returns "' +expected+'"');
          assert.deepEqual(values,wanted,path);
          if(kind==="full") phase="entries"; else step();
          break;
        }
        case "check":{
          const value=entries[read++][1];
          assert.deepEqual(values,[value,value],path);
          if(read===entries.length) step(); else phase="field";
          break;
        }
        default:assert.fail(path);
      }
      return Reflect.apply(fn,self,args);
    }});
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.equal(phase,"ready",path);
    assert.equal(i,n,path);
    assert.equal(objects.size+errors.size,n,path);
    return i;
  } finally {for(const restore of undo) restore();}
}
