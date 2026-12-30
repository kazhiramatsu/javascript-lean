import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const [scalar,range]=[
  ["test/intl402/PluralRules/prototype/select/string.js","a8f32a284af9eaa4c968a3b068e31296038d9038b82a330ab92e10c3bc3a7699"],
  ["test/intl402/PluralRules/prototype/selectRange/string.js","4832b8fabde232dbfb0f73164f874dcbc34c72b25793c02ee70eefff37c71b34"]
];
const files=new Map([scalar,range]);
const inputs=[0,1,2,3,4,5,10,100,1000,10000,100000,1000000];
const locales=["en","fr","pl","zh"];
const spaces=[9,11,12,65279,32,160,5760,...Array.from({length:11},(_,i)=>8192+i),
  0x202f,0x205f,0x3000,10,13,0x2028,0x2029];
const categories=new Set(["zero","one","two","few","many","other"]);

export const intlPluralTextSite=path=>files.has(path);
export const intlPluralTextCount=path=>path===scalar[0]?25536:path===range[0]?4032:0;
export function intlPluralTextMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(profile,"intlPluralText",path);
  assert.equal(row.sha256,files.get(path),path);
  const features=path===range[0]?["Intl.NumberFormat-v3"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function forms(n) {
  const spellings=[String(n)];
  for(const [radix,mark] of [[2,"b"],[8,"o"],[16,"x"]]) {
    const digits=n.toString(radix);
    spellings.push("0"+mark+digits,"0"+mark.toUpperCase()+digits);
  }
  return spellings;
}

function* sequence(pair) {
  for(const locale of locales) {
    yield {locale};
    for(const start of inputs) {
      if(pair) {
        for(const end of inputs) {
          yield {args:[start,end]};
          for(const str of forms(start)) yield {args:[str,String(end)],
            label:locale+": "+start+" - "+end+' as the Strings "'+str+'" and "'+end+
              '" resolve to the same category'};
        }
      } else for(const str of forms(start)) {
        const label=locale+": "+start+' as the String "'+str+'" resolves to the same category';
        yield {args:[start]};
        yield {args:[str],label};
        for(const code of spaces) {
          const ws=String.fromCharCode(code);
          const suffix=" white space U+"+code.toString(16).padStart(4,"0");
          yield {args:[ws+str],label:label+", with leading"+suffix};
          yield {args:[str+ws],label:label+", with trailing"+suffix};
          yield {args:[ws+str+ws],label:label+", with surrounding"+suffix};
        }
      }
    }
  }
}

export function traceIntlPluralText(ctx,script,path) {
  assert.ok(files.has(path),path);
  const pair=path===range[0],steps=sequence(pair),undo=[],instances=new Set();
  let actual=0,bases=0,assertions=0,receiver,pending,current,baseline;
  const hook=(obj,key,handlers)=>hookNumberUnit(undo,obj,key,handlers,path);
  try {
    const ctor=ctx.Intl.PluralRules;
    hook(ctx.Intl,"PluralRules",{construct(fn,args,target) {
      assert.equal(target,ctx.Intl.PluralRules,path);
      assert.equal(pending,undefined,path);
      const {locale}=steps.next().value;
      assert.equal(typeof locale,"string",path);
      assert.deepEqual(Array.from(args),[locale],path);
      receiver=Reflect.construct(fn,args,fn);
      assert.equal(Object.getPrototypeOf(receiver),ctor.prototype,path);
      instances.add(receiver);
      baseline=undefined;
      return receiver;
    }});
    hook(ctor.prototype,pair?"selectRange":"select",{apply(fn,self,args) {
      assert.equal(pending,undefined,path);
      assert.ok(instances.has(self),path);
      assert.equal(self,receiver,path);
      const {args:inputs,label}=steps.next().value;
      assert.equal(args.length,inputs.length,path);
      for(let i=0;i<inputs.length;i++) assert.equal(args[i],inputs[i],path);
      const result=Reflect.apply(fn,self,args);
      assert.ok(categories.has(result),path);
      actual++;
      if(label===undefined) {baseline=result;bases++;}
      else {
        assert.equal(result,baseline,label);
        pending=label;
        current=result;
      }
      return result;
    }});
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.ok(pending,path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],current,path);
      assert.equal(args[1],baseline,path);
      assert.equal(args[2],pending,path);
      const result=Reflect.apply(fn,self,args);
      pending=undefined;
      assertions++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:4200}),undefined,path);
    assert.ok(steps.next().done,path);
    assert.equal(instances.size,4,path);
    assert.equal(pending,undefined,path);
    assert.equal(assertions,intlPluralTextCount(path),path);
    assert.equal(bases,pair?576:336,path);
    assert.equal(actual,bases+assertions,path);
    return assertions;
  } finally {
    for(const restore of undo) restore();
  }
}
