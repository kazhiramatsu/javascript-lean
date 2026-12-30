import assert from "node:assert/strict";

const paths=new Map([
  ["test/intl402/DisplayNames/prototype/of/type-calendar-invalid.js","a48a0b8dd7a5c9ef12776c04ea7ee6ef8eecac86d3b582c97e5c408c96c2dbaa"],
  ["test/intl402/DisplayNames/prototype/of/type-calendar-valid.js","62353fbac63f9a0ab6998e815de6e0d120cb4045f312ed37c14b82e47749c7d9"],
  ["test/intl402/DisplayNames/prototype/of/type-datetimefield-invalid.js","7fd286da266346afd303e59fd3cfb4a12a63291978a1f8927d2ef6daabbc7690"],
  ["test/intl402/DisplayNames/prototype/of/type-datetimefield-valid.js","79527f85dfb93e5cab4f78b08ab23711dbc0f6fcc08a5889cfdc81f099396f3e"],
  ["test/intl402/DisplayNames/prototype/of/type-language-invalid.js","65cc40fe2294f6e4508c7aa030ea5d8a701b7c1a1cfa95397fe442fb79754717"],
  ["test/intl402/DisplayNames/prototype/of/type-region-invalid.js","38d46d844307323b82203b4d71e7ba7fce2d84473d66bb81503bfe3a0b29dbb2"]
]);
export const intlDisplayCodeSite=path=>paths.has(path);
export function intlDisplayCodeMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.equal(profile,"intlDisplayCode",path);
  const feature=path.endsWith("region-invalid.js")?"Intl.DisplayNames":"Intl.DisplayNames-v2";
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[feature],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

// Keep duplicates. The region script passes the same trailing hyphen twice.
function expected(path) {
  assert.ok(paths.has(path),path);
  const [,tag,form]=/type-([a-z]+)-(in)?valid\.js$/.exec(path);
  const category=tag==="datetimefield"?"dateTimeField":tag;
  const success=form===undefined;
  let codes;
  if(tag==="language") codes=["","a","abcdefghi","en-u-hebrew","aa-aaaa-bbbb","aa-aaaaa-aaaaa",
    "aa-bb-cc","1a","aa-1a","aa-1aa","@#$%@#$","en-US-","-en","en--GB","root","abcd-GB","abcd","en_GB"];
  else if(tag==="region") codes=["00","a","aaa","1111","","a01","a1","1a","1a1","-111","_111",
    "111-","111-"," aa","aa ","a c"];
  else if(tag==="datetimefield") codes=success ?
    ["era","year","quarter","month","weekOfYear","weekday","day","dayPeriod","hour","minute","second","timeZoneName"] :
    ["","timezoneName","timezonename","millisecond","seconds"," year","year "];
  else {
    const chunks=["123-abc","12345678-abcdefgh","123-abc-ABC","12345678-abcdefgh-ABCDEFGH"];
    const letters=["abcdefgh","ijklmnop","qrstuvwx","yzz"];
    codes=success?["01234567","899",...letters,...letters.map(x=>x.toUpperCase()),...chunks]:
      ["00","000000000","-00000000","_00000000","00000000-","00000000_"," abcdef","abcdef ","abc def",
        ...chunks.map(x=>x.replaceAll("-","_"))];
  }
  return {category,success,codes};
}

export function displayVisits(ctx,script,path,{category,codes,success}) {
  const C=ctx.Intl.DisplayNames, undo=[], seen=new Set();
  let instance, index=0, phase="constructor";
  function hook(obj,key,behavior) {
    const d=Object.getOwnPropertyDescriptor(obj,key);
    assert.equal(typeof d?.value,"function",path);
    Object.defineProperty(obj,key,{...d,value:new Proxy(d.value,behavior)});
    undo.unshift(()=>Object.defineProperty(obj,key,d));
  }
  try {
    hook(ctx.Intl,"DisplayNames",{
      construct(fn,args,target) {
        assert.equal(phase,"constructor",path);
        assert.equal(target,ctx.Intl.DisplayNames,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],undefined,path);
        assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(args[1]),["type"],path);
        assert.deepEqual(Object.getOwnPropertyDescriptor(args[1],"type"),
          {value:category,writable:true,enumerable:true,configurable:true},path);
        instance=Reflect.construct(fn,args,target);
        assert.equal(Object.getPrototypeOf(instance),fn.prototype,path);
        const state=instance.resolvedOptions();
        assert.deepEqual([state.type,state.style,state.fallback],[category,"long","code"],path);
        phase=success?"invoke":"throws";
        return instance;
      }
    });
    hook(C.prototype,"of",{
      apply(fn,self,args) {
        assert.equal(phase,"invoke",path);
        assert.equal(instance,self,path);
        assert.ok(index<codes.length,path);
        assert.deepEqual(Array.from(args),[codes[index]],path);
        if(success) {
          const value=Reflect.apply(fn,self,args);
          assert.equal(typeof value,"string",path);
          phase="sameValue";
          return value;
        }
        try {
          Reflect.apply(fn,self,args);
        } catch(error) {
          assert.equal(Object.getPrototypeOf(error),ctx.RangeError.prototype,path);
          assert.equal(error.constructor,ctx.RangeError,path);
          assert.ok(!seen.has(error),path);
          seen.add(error);
          phase="caught";
          throw error;
        }
        assert.fail(path+" unexpectedly accepted "+JSON.stringify(codes[index]));
      }
    });
    hook(ctx.assert,"throws",{
      apply(fn,self,args) {
        assert.equal(phase,"throws",path);
        assert.equal(args.length,3,path);
        assert.equal(args[0],ctx.RangeError,path);
        assert.equal(typeof args[1],"function",path);
        assert.equal(typeof args[2],"string",path);
        phase="invoke";
        const v=Reflect.apply(fn,self,args);
        assert.equal(phase,"caught",path);
        phase="throws";
        ++index;
        return v;
      }
    });
    hook(ctx.assert,"sameValue",{
      apply(fn,self,args) {
        assert.equal(phase,"sameValue",path);
        assert.equal(args.length,3,path);
        assert.deepEqual(Array.from(args).slice(0,2),["string","string"],path);
        assert.equal(typeof args[2],"string",path);
        const v=Reflect.apply(fn,self,args);
        phase="invoke";
        ++index;
        return v;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:2600}),undefined,path);
    assert.equal(phase,success?"invoke":"throws",path);
    assert.equal(ctx.displayNames,instance,path);
    assert.ok(index>0,path);
    assert.equal(index,codes.length,path);
    assert.equal(seen.size,success?0:index,path);
    return index;
  } finally {
    for(const restore of undo) restore();
  }
}

export function traceIntlDisplayCode(ctx,script,path) {
  return displayVisits(ctx,script,path,expected(path));
}
