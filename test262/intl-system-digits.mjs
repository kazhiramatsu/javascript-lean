import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/prototype/format/numbering-systems.js","950e64611362f51b4eea467e544aac96b6be134b6db623b33578a70f846036a3"]
]);
export const intlSystemDigitsSite=path=>paths.has(path);
export const intlSystemDigitsProfile=path=>paths.has(path)?"intlSystemDigits":undefined;
export function intlSystemDigitsMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlSystemDigitsProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],["testIntl.js"],["assert.js","sta.js","testIntl.js"],["sloppy","strict"]],path);
}

// ECMA-402 (2026) Table 30, separately encoded from the harness's UTF-16 strings.
const rows=[
  ["adlm",0x1e950],
  ["ahom",0x11730],
  ["arab",0x660],
  ["arabext",0x6f0],
  ["bali",0x1b50],
  ["beng",0x9e6],
  ["bhks",0x11c50],
  ["brah",0x11066],
  ["cakm",0x11136],
  ["cham",0xaa50],
  ["deva",0x966],
  ["diak",0x11950],
  ["fullwide",0xff10],
  ["gara",0x10d40],
  ["gong",0x11da0],
  ["gonm",0x11d50],
  ["gujr",0xae6],
  ["gukh",0x16130],
  ["guru",0xa66],
  ["hanidec",0x3007,0x4e00,0x4e8c,0x4e09,0x56db,0x4e94,0x516d,0x4e03,0x516b,0x4e5d],
  ["hmng",0x16b50],
  ["hmnp",0x1e140],
  ["java",0xa9d0],
  ["kali",0xa900],
  ["kawi",0x11f50],
  ["khmr",0x17e0],
  ["knda",0xce6],
  ["krai",0x16d70],
  ["lana",0x1a80],
  ["lanatham",0x1a90],
  ["laoo",0xed0],
  ["latn",0x30],
  ["lepc",0x1c40],
  ["limb",0x1946],
  ["mathbold",0x1d7ce],
  ["mathdbl",0x1d7d8],
  ["mathmono",0x1d7f6],
  ["mathsanb",0x1d7ec],
  ["mathsans",0x1d7e2],
  ["mlym",0xd66],
  ["modi",0x11650],
  ["mong",0x1810],
  ["mroo",0x16a60],
  ["mtei",0xabf0],
  ["mymr",0x1040],
  ["mymrepka",0x116da],
  ["mymrpao",0x116d0],
  ["mymrshan",0x1090],
  ["mymrtlng",0xa9f0],
  ["nagm",0x1e4f0],
  ["newa",0x11450],
  ["nkoo",0x7c0],
  ["olck",0x1c50],
  ["onao",0x1e5f1],
  ["orya",0xb66],
  ["osma",0x104a0],
  ["outlined",0x1ccf0],
  ["rohg",0x10d30],
  ["saur",0xa8d0],
  ["segment",0x1fbf0],
  ["shrd",0x111d0],
  ["sind",0x112f0],
  ["sinh",0xde6],
  ["sora",0x110f0],
  ["sund",0x1bb0],
  ["sunu",0x11bf0],
  ["takr",0x116c0],
  ["talu",0x19d0],
  ["tamldec",0xbe6],
  ["telu",0xc66],
  ["thai",0xe50],
  ["tibt",0xf20],
  ["tirh",0x114d0],
  ["tnsa",0x16ac0],
  ["tols",0x11de0],
  ["vaii",0xa620],
  ["wara",0x118e0],
  ["wcho",0x1e2f0]
].map(([key,...points])=>{
  const cps=points.length===1?Array.from({length:10},(_,i)=>points[0]+i):points;
  return {key,values:cps.map(cp=>String.fromCodePoint(cp)),text:String.fromCodePoint(...cps)};
});

function environment(ctx,path) {
  assert.ok(paths.has(path),path);
  const table=ctx.numberingSystemDigits;
  const C=ctx.Intl.NumberFormat;
  assert.equal(Object.getPrototypeOf(table),ctx.Object.prototype,path);
  assert.equal(rows.length,78,path);
  assert.deepEqual(Reflect.ownKeys(table),rows.map(r=>r.key),path);
  const base=new C().resolvedOptions();
  assert.ok(["en","en-US","en-GB"].includes(base.locale),path+" "+base.locale);
  assert.equal(base.numberingSystem,"latn",path);
  const supported=ctx.Intl.supportedValuesOf("numberingSystem");
  for(const {key,text,values} of rows) {
    const context=path+" "+key;
    assert.equal(values.length,10,context);
    assert.deepEqual(Object.getOwnPropertyDescriptor(table,key),
      {value:text,writable:true,configurable:true,enumerable:true},context);
    assert.ok(supported.includes(key),context);
    const nf=new C(undefined,{numberingSystem:key});
    const ro=nf.resolvedOptions();
    assert.equal(ro.locale,base.locale,context);
    assert.equal(ro.numberingSystem,key,context);
    assert.deepEqual([ro.style,ro.minimumIntegerDigits,ro.minimumFractionDigits,
      ro.maximumFractionDigits,ro.roundingMode,ro.signDisplay,ro.notation],
    ["decimal",1,0,3,"halfExpand","auto","standard"],context);
    // The locale assumption is about affixes, not which code point was returned.
    for(let i=0;i<10;i++) {
      const parts=nf.formatToParts(i);
      assert.equal(parts.length,1,context+" "+i);
      assert.equal(parts[0].type,"integer",context+" "+i);
    }
  }
  return rows.length*11;
}

export function preflightIntlSystemDigits(ctx,path) { return environment(ctx,path); }

export function traceIntlSystemDigits(ctx,script,path) {
  const total=environment(ctx,path);
  const undo=[];
  const hook=(obj,k,events)=>hookNumberUnit(undo,obj,k,events,path);
  let phase="entries", index=0, n=0, checked=0, current, receiver, bound;
  const at=()=>path+" "+index+" "+n;
  const C=ctx.Intl.NumberFormat;
  try {
    hook(ctx.Object,"entries",{apply(fn,self,args) {
      assert.equal(phase,"entries",at());
      assert.equal(self,ctx.Object,at());
      assert.equal(args.length,1,at());
      assert.equal(args[0],ctx.numberingSystemDigits,at());
      const result=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(result),ctx.Array.prototype,at());
      assert.equal(result.length,rows.length,at());
      for(let k=0;k<rows.length;k++) {
        assert.equal(Object.getPrototypeOf(result[k]),ctx.Array.prototype,at());
        assert.deepEqual(Array.from(result[k]),[rows[k].key,rows[k].text],at());
      }
      phase="width";
      return result;
    }});
    hook(ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      assert.equal(phase,"construct",at());
      assert.equal(target,ctx.Intl.NumberFormat,at());
      assert.equal(args.length,2,at());
      assert.equal(args[0],undefined,at());
      const bag=args[1];
      assert.equal(Object.getPrototypeOf(bag),ctx.Object.prototype,at());
      assert.deepEqual(Reflect.ownKeys(bag),["numberingSystem"],at());
      assert.deepEqual(Object.getOwnPropertyDescriptor(bag,"numberingSystem"),
        {value:rows[index].key,writable:true,enumerable:true,configurable:true},at());
      let reads=0;
      const supplied=new Proxy(bag,{get(o,k,r) {
        if(k==="numberingSystem") reads++;
        return Reflect.get(o,k,r);
      }});
      receiver=Reflect.construct(fn,[undefined,supplied],target);
      assert.equal(reads,1,at());
      assert.equal(Object.getPrototypeOf(receiver),C.prototype,at());
      assert.equal(receiver.resolvedOptions().numberingSystem,rows[index].key,at());
      phase="getter";
      bound=undefined;
      return receiver;
    }});
    const d=Object.getOwnPropertyDescriptor(C.prototype,"format");
    Object.defineProperty(C.prototype,"format",{...d,get:new Proxy(d.get,{apply(fn,self,args) {
      assert.equal(phase,"getter",at());
      assert.equal(args.length,0,at());
      assert.equal(self,receiver,at());
      const saved=Reflect.apply(fn,self,args);
      if(n===0) bound=saved;
      assert.equal(saved,bound,at());
      phase="call";
      return new Proxy(saved,{apply(f,that,argv) {
        assert.equal(phase,"call",at());
        assert.equal(that,receiver,at());
        assert.deepEqual(Array.from(argv),[n],at());
        current=Reflect.apply(f,that,argv);
        assert.equal(current,rows[index].values[n],at());
        phase="digit";
        return current;
      }});
    }})});
    undo.unshift(()=>Object.defineProperty(C.prototype,"format",d));
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(self,ctx.assert,at());
      if(phase==="width") {
        assert.deepEqual(Array.from(args),[10,10],at());
        phase="construct";
      } else {
        assert.equal(phase,"digit",at());
        const r=rows[index];
        assert.deepEqual(Array.from(args),[current,r.values[n],
          "numberingSystem: "+r.key+", digit: "+n],at());
        if(++n===10) {
          n=0;
          phase=++index===rows.length?"done":"width";
        } else phase="getter";
      }
      const result=Reflect.apply(fn,self,args);
      checked++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:3000}),undefined,path);
    assert.equal(phase,"done",path);
    assert.equal(checked,total,path);
    return checked;
  } finally {
    for(const restore of undo) restore();
  }
}
