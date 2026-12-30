import assert from "node:assert/strict";

const files=new Map([
  ["test/intl402/Intl/getCanonicalLocales/Locale-object.js",{kind:"array",
    sha256:"fedb482002edd0f7f8fa5edad8057a45ab5aed337cfb20bb9125d7cd8d20b42f"}],
  ["test/intl402/Locale/canonicalize-locale-list-take-locale.js",{kind:"patched",
    sha256:"6bf5889a5a5525d6fdf7684569e86b1ca32fa18bb071765de1b8916c4e1ef4cb"}],
  ["test/intl402/Locale/constructor-locale-object.js",{kind:"copy",
    sha256:"c4c6ac019b341d0660e8f3869943e39312b45e21e36f178abef600505aef243d"}],
  ["test/intl402/Locale/instance-extensibility.js",{kind:"extensible",
    sha256:"e0f8a720a9583e6b2491fbee5aaa7e391da4daa29f65bb18915b6390a755f5e5"}],
  ["test/intl402/Locale/instance.js",{kind:"prototype",
    sha256:"7927854a2abdbde528f269e4d43dcadcce3a538d4773832975d0da2dbd8c8143"}]
]);
export const intlLocaleSlotSite=path=>files.has(path);
export function intlLocaleSlotProfile(path) {
  if(files.has(path)) return files.get(path).kind==="array"?"intlLocaleSlotArray":"intlLocaleSlot";
}
export function intlLocaleSlotMetadata(row,profile) {
  const {path}=row,entry=files.get(path);
  assert.ok(entry,path);
  assert.equal(profile,intlLocaleSlotProfile(path),path);
  assert.equal(row.sha256,entry.sha256,path);
  const includes=entry.kind==="array"?["compareArray.js"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.Locale"],includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

// The trace runs in a second realm. Poisoning @@toPrimitive detects even
// a hidden conversion which would otherwise happen to yield the right tag.
export function traceIntlLocaleSlot(ctx,script,path) {
  const {kind}=files.get(path);
  const intl=ctx.Intl,locale=intl.Locale,proto=locale.prototype;
  const undo=[],objects=[],results=new Set(),events=[];
  const say=proto.toString,co=Object.getOwnPropertyDescriptor(proto,"collation").get;
  const spec={
    array:{inputs:["en-gb-oxendict","jp","fr-CA"],
      values:["en-GB-oxendict","jp-u-ca-gregory","fr-CA"],events:["c","c","c","g","compare"]},
    patched:{inputs:["ar","fa"],values:["ar","fa"],events:["c","sub","g","g","g"]},
    copy:{inputs:["en-US",0,"zh-u-co-unihan",2],values:["en-US","en-GB","zh-u-co-unihan","zh-u-co-zhuyin"],
      events:["c","c","say0","say1","c","c","say2","say3","co2","co3"]},
    extensible:{inputs:["en"],values:["en"],events:["c","open"]},
    prototype:{inputs:["en"],values:["en"],events:["c","proto"]},
  }[kind];
  const id=x=>objects.indexOf(x),tag=x=>Reflect.apply(say,x,[]);
  function patch(obj,k,type,intercept){
    const d=Object.getOwnPropertyDescriptor(obj,k);
    assert.ok(d,path);
    Object.defineProperty(obj,k,{...d,[type]:new Proxy(d[type],intercept)});
    undo.unshift(()=>Object.defineProperty(obj,k,d));
    if(type==="value") return obj[k];
  }
  function option(v,key,value) {
    assert.equal(Object.getPrototypeOf(v),ctx.Object.prototype,path);
    assert.deepEqual(Reflect.ownKeys(v),[key],path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(v,key),
      {value,writable:true,configurable:true,enumerable:true},path);
  }
  function array(value,expected) {
    assert.ok(Array.isArray(value),path);
    assert.equal(Object.getPrototypeOf(value),ctx.Array.prototype,path);
    assert.deepEqual(Array.from(value),expected,path);
    assert.deepEqual(Reflect.ownKeys(value),[...expected.map((_,i)=>String(i)),"length"],path);
    for(let i=0;i<expected.length;i++) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(value,i),
        {value:expected[i],configurable:true,writable:true,enumerable:true},path);
    }
  }
  try {
    assert.ok(!(Symbol.toPrimitive in proto),path);
    Object.defineProperty(proto,Symbol.toPrimitive,{configurable:true,
      get(){events.push("converted");assert.fail(path);}});
    undo.unshift(()=>Reflect.deleteProperty(proto,Symbol.toPrimitive));
    const wrapper=patch(intl,"Locale","value",{construct(fn,args,target){
      const i=objects.length,base=spec.inputs[i];
      const subclass=kind==="patched"&&i===1;
      const given=kind==="copy"&&(i===1||i===3)||kind==="array"&&i===1;
      assert.ok(i<spec.inputs.length,path);
      assert.equal(args.length,subclass||given?2:1,path);
      assert.equal(args[0],typeof base==="number"?objects[base]:base,path);
      if(subclass){
        assert.notEqual(target,wrapper,path);
        assert.equal(Object.getPrototypeOf(target),wrapper,path);
        assert.equal(Object.getPrototypeOf(target.prototype),proto,path);
        assert.equal(typeof Object.getOwnPropertyDescriptor(target.prototype,"toString").value,"function",path);
        assert.equal(args[1],undefined,path);
      } else assert.equal(target,wrapper,path);
      if(given) {
        if(kind==="array") option(args[1],"calendar","gregory");
        else if(i===1) option(args[1],"region","GB");
        else option(args[1],"collation","zhuyin");
      }
      const result=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(result),target.prototype,path);
      assert.equal(id(result),-1,path);
      assert.equal(tag(result),spec.values[i],path);
      objects.push(result);
      events.push(subclass?"sub":"c");
      return result;
    }});
    patch(proto,"toString","value",{apply(fn,self,args){
      const value=Reflect.apply(fn,self,args);
      assert.equal(args.length,0,path);
      assert.equal(value,spec.values[id(self)],path);
      events.push("say"+id(self));
      return value;
    }});
    patch(proto,"collation","get",{apply(fn,self,args){
      const value=Reflect.apply(fn,self,args);
      assert.equal(args.length,0,path);
      assert.equal(value,id(self)===2?"unihan":"zhuyin",path);
      events.push("co"+id(self));
      return value;
    }});
    patch(intl,"getCanonicalLocales","value",{apply(fn,self,args){
      assert.equal(self,intl,path);
      assert.equal(args.length,1,path);
      const i=results.size;
      let expected;
      if(kind==="array") {
        array(args[0],["fr-CA",objects[0],"de",objects[1],"zh",objects[2]]);
        expected=["fr-CA","en-GB-oxendict","de","jp-u-ca-gregory","zh"];
      } else if(i===2){
        array(args[0],[objects[0],"zh",objects[1]]);
        expected=["ar","zh","fa"];
      } else {
        assert.equal(args[0],objects[i],path);
        expected=[spec.values[i]];
      }
      const result=Reflect.apply(fn,self,args);
      assert.ok(!results.has(result)&&result!==args[0],path);
      results.add(result);
      array(result,expected);
      events.push("g");
      return result;
    }});
    if(kind==="array") patch(ctx.assert,"compareArray","value",{apply(fn,self,args){
      assert.equal(args.length,2,path);
      assert.ok(results.has(args[0]),path);
      assert.notEqual(args[0],args[1],path);
      array(args[1],Array.from(args[0]));
      events.push("compare");
      return Reflect.apply(fn,self,args);
    }});
    if(kind==="extensible"||kind==="prototype") {
      const ext=kind==="extensible";
      patch(ctx.Object,ext?"isExtensible":"getPrototypeOf","value",{apply(fn,self,args){
        const result=Reflect.apply(fn,self,args);
        if(objects.length&&args[0]===objects[0]){
          assert.equal(result,ext?true:proto,path);
          events.push(ext?"open":"proto");
        }
        return result;
      }});
    }
    assert.equal(script.runInContext(ctx,{timeout:4000}),undefined,path);
    assert.deepEqual(events,spec.events,path);
    assert.deepEqual(objects.map(tag),spec.values,path);
    if(kind==="copy") {
      assert.equal(Reflect.apply(co,objects[2],[]),"unihan",path);
      assert.equal(Reflect.apply(co,objects[3],[]),"zhuyin",path);
    }
    return objects.length+results.size;
  } finally {for(const restore of undo) restore();}
}
