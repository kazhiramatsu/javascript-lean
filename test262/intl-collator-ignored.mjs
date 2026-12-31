import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/Collator/ignore-invalid-unicode-ext-values.js","f7787111597e58c0df76764af802e5e1958e2337466ab36ac6433ad67d909fda"]
]);
export const intlCollatorIgnoredSite=path=>paths.has(path);
export function intlCollatorIgnoredProfile(path) {
  if (paths.has(path)) return "intlCollatorIgnored";
}
export function intlCollatorIgnoredMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlCollatorIgnoredProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  const files=["compareArray.js","testIntl.js"];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],files,["assert.js","sta.js",...files],["sloppy","strict"]],path);
}

const domain=["hello","你好","こんにちは","pêche","peché","1","9","10",
  "\u1ee5\u031b","u\u031b\u0323","\u01b0\u0323","u\u0323\u031b",
  "\u212b","\u00c5","A\u030a"];
const flags=["true","false","invalid"];
const table={
  co:["standard","search","invalid"],ka:["noignore","shifted","invalid"],
  kb:flags,kc:flags,kh:flags,kk:flags,kr:["latn-hira-hani","hani-hira-latn","invalid"],
  ks:["level1","level2","level3","level4","identic","invalid"],
  vt:["1234-5678-9abc-edf0","invalid"]
};
const keys=Object.keys(table);
const suffixes=keys.flatMap(k=>table[k].map(v=>"-u-"+k+"-"+v));
const signs=(f,path)=>domain.map(x=>domain.map(y=>{
  const n=f(x,y);
  assert.equal(typeof n,"number",path);
  assert.ok(!Number.isNaN(n),path);
  return n<0?-1:n>0?1:0;
}));

function sorted(matrix) {
  const order=[];
  for (let j=0;j<domain.length;j++) {
    let i=order.length;
    while(i>0&&matrix[j][order[i-1]]<0) i--;
    order.splice(i,0,j);
  }
  return order.map(i=>domain[i]);
}
function environment(ctx,path) {
  assert.ok(paths.has(path),path);
  const C=ctx.Intl.Collator, base=new C().resolvedOptions().locale;
  assert.ok(["en","en-US","en-GB","de","de-DE"].includes(base),path+" default "+base);
  const plain=new C([base]), record=plain.resolvedOptions();
  assert.equal(record.locale,base,path);
  assert.equal(record.collation,"default",path);
  assert.equal(record.sensitivity,"variant",path);
  assert.equal(record.usage,"sort",path);
  assert.equal(typeof record.ignorePunctuation,"boolean",path);
  const serialized=JSON.stringify(record), matrix=signs(plain.compare,path);
  for (let i=0;i<domain.length;i++) for (let j=0;j<domain.length;j++) {
    assert.equal(matrix[i][j]+matrix[j][i],0,path);
    for (let k=0;k<domain.length;k++) if (matrix[i][j]<=0&&matrix[j][k]<=0)
      assert.ok(matrix[i][k]<=0,path);
  }
  const expected=sorted(matrix);
  return {base,serialized,matrix,expected};
}

export function preflightIntlCollatorIgnored(ctx,path) {
  const {base,matrix,serialized}=environment(ctx,path);
  for (const ext of suffixes) {
    const trial=new ctx.Intl.Collator([base+ext]);
    assert.deepEqual(signs(trial.compare,path),matrix,path+" "+ext);
    assert.equal(JSON.stringify(trial.resolvedOptions()),serialized,path+" "+ext);
  }
  assert.equal(suffixes.length,29,path);
  return suffixes.length*3;
}

export function traceIntlCollatorIgnored(ctx,script,path) {
  const {base,matrix,serialized,expected}=environment(ctx,path);
  const C=ctx.Intl.Collator, proto=C.prototype, undo=[];
  const hook=(obj,k,h)=>hookNumberUnit(undo,obj,k,h,path);
  const getter=Object.getOwnPropertyDescriptor(proto,"compare");
  const results=new Set(), instances=new Set();
  let phase="default",index=-2,instance,record,sorter,source,copy,checked=0;
  function step(from,to) {
    assert.equal(phase,from,path+" "+index);
    phase=to;
  }
  try {
    hook(ctx.Intl,"Collator",{construct(fn,args,target) {
      step(index===-2?"default":"construct","read");
      assert.equal(target,ctx.Intl.Collator,path);
      if (index===-2) {
        source=ctx.testArray;
        assert.equal(Object.getPrototypeOf(source),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(source),domain,path);
        assert.equal(args.length,0,path);
      } else {
        assert.equal(args.length,1,path);
        assert.equal(Object.getPrototypeOf(args[0]),ctx.Array.prototype,path);
        assert.deepEqual(Array.from(args[0]),[base+(index===-1?"":suffixes[index])],path);
      }
      instance=Reflect.construct(fn,args,target);
      assert.ok(!instances.has(instance),path);
      instances.add(instance);
      return instance;
    }});
    hook(proto,"resolvedOptions",{apply(fn,self,args) {
      assert.equal(self,instance,path);
      assert.equal(args.length,0,path);
      step("read",index===-2?"helper":index===-1?"baselineJSON":"locale");
      record=Reflect.apply(fn,self,args);
      assert.ok(!results.has(record),path);
      results.add(record);
      assert.equal(record.locale,base,path);
      return record;
    }});
    hook(ctx,"getLocaleBaseName",{apply(fn,self,args) {
      step("helper","construct");
      assert.deepEqual(Array.from(args),[base],path);
      const got=Reflect.apply(fn,self,args);
      assert.equal(got,base,path);
      index=-1;
      return got;
    }});
    hook(ctx.JSON,"stringify",{apply(fn,self,args) {
      if (args[0]!==record) return Reflect.apply(fn,self,args);
      assert.equal(self,ctx.JSON,path);
      assert.equal(args.length,1,path);
      if (index===-1) step("baselineJSON","getter");
      else if (phase==="left") step("left","message");
      else step("message","json");
      const s=Reflect.apply(fn,self,args);
      assert.equal(s,serialized,path);
      return s;
    }});
    Object.defineProperty(proto,"compare",{...getter,get:new Proxy(getter.get,{
      apply(fn,self,args) {
        step("getter","sort");
        assert.equal(self,instance,path);
        assert.equal(args.length,0,path);
        sorter=Reflect.apply(fn,self,args);
        // Validate the exact callback the Script hands to sort.
        assert.deepEqual(signs(sorter,path),matrix,path+" "+index);
        return sorter;
      }
    })});
    undo.unshift(()=>Object.defineProperty(proto,"compare",getter));
    hook(ctx.Array.prototype,"sort",{apply(fn,self,args) {
      if(args[0]!==sorter||sorter===undefined) return Reflect.apply(fn,self,args);
      step("sort",index===-1?"keys":"array");
      assert.equal(args.length,1,path);
      if (index===-1) {
        copy=self;
        assert.notEqual(copy,source,path);
        assert.equal(Object.getPrototypeOf(copy),ctx.Array.prototype,path);
      } else {
        assert.equal(self,source,path);
        assert.equal(ctx.defaultSortedArray,copy,path);
      }
      assert.deepEqual(Array.from(self),index>0?expected:domain,path);
      const value=Reflect.apply(fn,self,args);
      assert.equal(value,self,path);
      assert.deepEqual(Array.from(self),expected,path);
      assert.deepEqual(Array.from(copy),expected,path);
      return value;
    }});
    hook(ctx.Object,"getOwnPropertyNames",{apply(fn,self,args) {
      const names=Reflect.apply(fn,self,args);
      if (args[0]!==ctx.keyValues) return names;
      step("keys","construct");
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      assert.deepEqual(Array.from(names),keys,path);
      for (const k of keys) assert.deepEqual(Array.from(args[0][k]),table[k],path);
      index=0;
      return names;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      const first=phase==="locale";
      if(first) step("locale","left");
      else step("json","getter");
      assert.equal(args[0],first?base:serialized,path);
      assert.equal(args[1],args[0],path);
      assert.equal(typeof args[2],"string",path);
      const result=Reflect.apply(fn,self,args);
      checked++;
      return result;
    }});
    hook(ctx.assert,"compareArray",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],source,path);
      assert.equal(args[1],copy,path);
      const result=Reflect.apply(fn,self,args);
      step("array",++index===suffixes.length?"done":"construct");
      checked++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3700}),undefined,path);
    assert.equal(phase,"done",path);
    assert.equal(results.size,31,path);
    assert.equal(instances.size,31,path);
    assert.equal(checked,87,path);
    return checked;
  } finally {
    for (const restore of undo) restore();
  }
}
