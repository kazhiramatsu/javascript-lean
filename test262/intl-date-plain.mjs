import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const cases=new Map([
  ["test/intl402/DateTimeFormat/prototype/format/temporal-plaindate-formatting-timezonename.js",["abea3b0880513ab448982b812a1d18786a61dc24227865acc4af64309601273f","PlainDate","format"]],
  ["test/intl402/DateTimeFormat/prototype/format/temporal-plaindatetime-formatting-timezonename.js",["c2699bf1378d6ec6328977cf608185ac1b3151933fa6560b80988c6157abcc45","PlainDateTime","format"]],
  ["test/intl402/DateTimeFormat/prototype/format/temporal-plainmonthday-formatting-timezonename.js",["24d9e510f5b99f5c1db24fd4704b3a771752029e3960a34f956a6912da0a9650","PlainMonthDay","format"]],
  ["test/intl402/DateTimeFormat/prototype/format/temporal-plaintime-formatting-timezonename.js",["0f4561435017424c2bd6957d44958131c000af1b4024df3953dc3ba856ca03c1","PlainTime","format"]],
  ["test/intl402/DateTimeFormat/prototype/format/temporal-plainyearmonth-formatting-timezonename.js",["6939f1aa8f749372455aa717b3b998ba846650b1b8e4574cabbccfd8a5eb73aa","PlainYearMonth","format"]],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-plaindate-formatting-timezonename.js",["48370c77fff4eaa6b6759a71736ba8c7a489b8db03d98403448ab000b5bcbd41","PlainDate","formatRange"]],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-plaindatetime-formatting-timezonename.js",["d749b0dcf28000390bf3fb6d3b2defaaaa9d61ee6865ca4eeb6ed74538d38ca0","PlainDateTime","formatRange"]],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-plainmonthday-formatting-timezonename.js",["6a3071b1a1a2c6e0535e8a970935ebb82effbeb51ff09d5e427cf27c28d55375","PlainMonthDay","formatRange"]],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-plaintime-formatting-timezonename.js",["994b574346506828825e603fbb33ddb94ffaa382fdc1ab5c438122ce1baa8f6b","PlainTime","formatRange"]],
  ["test/intl402/DateTimeFormat/prototype/formatRange/temporal-plainyearmonth-formatting-timezonename.js",["7bc69cae2bcc098ef2eb79ef1bba7ba8522ecd0557cfa46218c2c01930461a2e","PlainYearMonth","formatRange"]],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-plaindate-formatting-timezonename.js",["59bc1ce7f993468f221ac1c8f23383e6b0c3697a290728c92bde5ee6805dc26d","PlainDate","formatRangeToParts"]],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-plaindatetime-formatting-timezonename.js",["dc5f5d874809dc032cb007c1c6321f7a25b97024f1ce43ffef746f6e81683d22","PlainDateTime","formatRangeToParts"]],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-plainmonthday-formatting-timezonename.js",["e3105d68895a43adff4f1744e30bbdc3ae15ca3016d1058dee6366622c2cca62","PlainMonthDay","formatRangeToParts"]],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-plaintime-formatting-timezonename.js",["6c2ca0760132fcc60664f2e1b5c4a24687b9ab65dd347128091bba0d0d26d215","PlainTime","formatRangeToParts"]],
  ["test/intl402/DateTimeFormat/prototype/formatRangeToParts/temporal-plainyearmonth-formatting-timezonename.js",["ae34aca46c86d2f9ce4cf2eb38410c349391e91dd8c3a3cd8819a29fb81dccf1","PlainYearMonth","formatRangeToParts"]],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-plaindate-formatting-timezonename.js",["526afda7acf7ac88aee0d32baf0bea98a2683ea07daaa1006fe3cef66f83244e","PlainDate","formatToParts"]],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-plaindatetime-formatting-timezonename.js",["02f90733cc0a7757e68cdd97f3fe7f6a3ecfa5ad3ab142b9c4f48c93ba01dbaf","PlainDateTime","formatToParts"]],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-plainmonthday-formatting-timezonename.js",["ddce1d32d98334eacdc3d1a3e2f65df74e60526adbbbdde3f3df66ab8a0b4e74","PlainMonthDay","formatToParts"]],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-plaintime-formatting-timezonename.js",["6d4d28e4c426840700cbb025e663c15e08253ffcfbb40b75e3a7eef3023f7a22","PlainTime","formatToParts"]],
  ["test/intl402/DateTimeFormat/prototype/formatToParts/temporal-plainyearmonth-formatting-timezonename.js",["4ef2973ec91ea8de19698e2d3f158a4e6731d9f2a86dd1a2e68e251aa6d59265","PlainYearMonth","formatToParts"]]
]);
const styles=["long","short","shortOffset","longOffset","shortGeneric","longGeneric"];
const field=value=>({value,enumerable:true,writable:true,configurable:true});
const definitions={
  PlainDate:{
    args:[[2026,1,5],[2026,1,6]],components:["year","month","day"],
    reference:[2026,0,5],wall:[[2026,0,5,12],[2026,0,6,12]],
  },
  PlainDateTime:{
    args:[[2026,1,5,11,22],[2026,1,5,11,23]],components:["year","month","day","hour","minute","second"],
    reference:[2026,0,5,11,22],wall:[[2026,0,5,11,22],[2026,0,5,11,23]],
  },
  PlainMonthDay:{
    args:[[1,5,"gregory",1972],[1,6,"gregory",1972]],components:["month","day"],
    reference:[1972,0,5],wall:[[1972,0,5,12],[1972,0,6,12]],
  },
  PlainTime:{
    args:[[12,34],[18,45]],components:["hour","minute","second"],
    reference:[1970,0,1,12,34],wall:[[1970,0,1,12,34],[1970,0,1,18,45]],
  },
  PlainYearMonth:{
    args:[[2026,1,"gregory",1],[2026,2,"gregory",1]],components:["year","month"],
    reference:[2026,0,1],wall:[[2026,0,1,12],[2026,1,1,12]],
  }
};

export function intlDatePlainProfile(path) {
  const row=cases.get(path);
  if(row) return row[2].endsWith("ToParts")?"intlDatePlainParts":"intlDatePlainText";
}
export function intlDatePlainMetadata(row,profile) {
  const {path}=row;
  assert.ok(cases.has(path),path);
  assert.equal(row.sha256,cases.get(path)[0],path);
  assert.equal(profile,intlDatePlainProfile(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Temporal"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}
function local(formatter,path) {
  const o=formatter.resolvedOptions();
  assert.match(o.locale,/^en-US(?:-u-ca-gregory)?$/,path);
  assert.deepEqual([o.timeZone,o.calendar,o.numberingSystem],["UTC","gregory","latn"],path);
}

function entries(ctx,items,pair,path,fresh) {
  assert.ok(Array.isArray(items)&&items.length>0,path);
  assert.equal(Object.getPrototypeOf(items),ctx.Array.prototype,path);
  if(fresh) fresh(items);
  assert.deepEqual(Reflect.ownKeys(items),Array.from({length:items.length},(_,i)=>String(i)).concat("length"),path);
  const keys=pair?["type","value","source"]:["type","value"];
  // Avoid invoking the instrumented iterator while inspecting guest arrays.
  return Array.from({length:items.length},(_,i)=>{
    const item=items[i];
    assert.deepEqual(Object.getOwnPropertyDescriptor(items,String(i)),field(item),path);
    assert.equal(Object.getPrototypeOf(item),ctx.Object.prototype,path);
    if(fresh) fresh(item);
    assert.deepEqual(Reflect.ownKeys(item),keys,path);
    for(const key of keys) {
      assert.equal(typeof item[key],"string",path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(item,key),field(item[key]),path);
    }
    if(pair) assert.ok(["startRange","endRange","shared"].includes(item.source),path);
    return {type:item.type,value:item.value,...(pair?{source:item.source}:{})};
  });
}

// The reference calls use ordinary epoch-millisecond inputs, never a
// Temporal operand. Best-fit data and the label alphabet are explicit
// conditions. The rendered text must have a partition of the same shape,
// even when a native text API uses spaces instead of the part separators.
function plan(ctx,path) {
  const [,family,name]=cases.get(path),def=definitions[family];
  const pair=name.startsWith("formatRange"),parts=name.endsWith("ToParts");
  const locale=family==="PlainMonthDay"?"en-US-u-ca-gregory":"en-US";
  const arity=pair?2:1,DF=ctx.Intl.DateTimeFormat;
  assert.equal(typeof ctx.Temporal[family],"function",path);
  const numeric=Object.fromEntries(def.components.map(key=>[key,"numeric"]));
  const plain=new DF(locale,{...numeric,timeZone:"UTC"});
  local(plain,path);
  const stamps=def.wall.slice(0,arity).map(args=>ctx.Date.UTC(...args));
  const refParts=entries(ctx,pair?plain.formatRangeToParts(...stamps):plain.formatToParts(...stamps),pair,path);
  const allowed=new Set([...def.components,"literal"]);
  if(allowed.has("hour")) allowed.add("dayPeriod");
  for(const item of refParts) assert.ok(allowed.has(item.type),path+" unsupported pattern column "+item.type);
  const ref=ctx.Date.UTC(...def.reference);
  const base=[];
  let text;
  if(!parts) {
    text=pair?plain.formatRange(...stamps):plain.format(...stamps);
    let consumed=0;
    for(const item of refParts) {
      const piece=text.slice(consumed,consumed+item.value.length);
      if(piece!==item.value) {
        assert.equal(item.type,"literal",path);
        assert.equal(piece,item.value.replace(/[\u00a0\u202f]/g," "),path);
      }
      assert.doesNotMatch(piece,/[CGU]/,path);
      consumed+=piece.length;
    }
    assert.equal(consumed,text.length,path);
    for(const timeZoneName of styles) {
      const context=new DF(locale,{timeZoneName});
      local(context,path);
      const items=entries(ctx,context.formatToParts(ref),false,path);
      const zones=items.filter(x=>x.type==="timeZoneName");
      assert.ok(zones.length>0,path);
      for(const x of zones) assert.match(x.value,/^[CGU]/,path);
      base.push(items);
    }
  }
  const assertions=styles.length*(parts?1+refParts.length:2);
  return {family,name,def,pair,parts,locale,arity,refParts,ref,base,text,assertions};
}
export function preflightIntlDatePlain(ctx,path) {
  return plan(ctx,path).assertions;
}

// A separate run checks the calls, allocations, iterator lifetime and
// every assertion. Hooks are installed only after the independent plan.
export function traceIntlDatePlain(ctx,script,path) {
  const {family,name,def,parts,pair,locale,arity,refParts,ref,base,text,assertions}=plan(ctx,path);
  const undo=[],objects=[],all=new Set(),DF=ctx.Intl.DateTimeFormat;
  let phase="create",index=0,reads=0,count=0,dtf,ordinary,out;
  const hook=(o,k,traps)=>hookNumberUnit(undo,o,k,traps,path);
  function step(from,to) {
    assert.equal(phase,from,path+" expected "+from+" got "+phase+" at style "+index);
    phase=to;
  }
  function fresh(x) {
    assert.ok(!all.has(x),path);
    all.add(x);
  }
  function complete() {
    ++index;
    dtf=undefined;
    ordinary=undefined;
    out=undefined;
    phase="advance";
  }
  function invoke(fn,self,args) {
    step("format","inside");
    assert.equal(self,dtf,path);
    assert.equal(args.length,arity,path);
    objects.forEach((x,i)=>assert.equal(x,args[i],path));
    out=Reflect.apply(fn,self,args);
    if(parts) {
      assert.deepEqual(entries(ctx,out,pair,path,fresh),refParts,path+" numeric schedule");
      step("inside","array");
    } else {
      assert.equal(out,text,path+" numeric text");
      step("inside","typeof");
    }
    return out;
  }
  try {
    hook(ctx.Temporal,family,{construct(fn,args,target) {
      step("create","creating");
      assert.equal(target,ctx.Temporal[family],path);
      assert.deepEqual(Array.from(args),def.args[objects.length],path);
      const operand=Reflect.construct(fn,args,target);
      fresh(operand);
      assert.equal(Object.getPrototypeOf(operand),fn.prototype,path);
      if(family!=="PlainTime") {
        assert.equal(operand.calendarId,["PlainMonthDay","PlainYearMonth"].includes(family)?"gregory":"iso8601",path);
      }
      objects.push(operand);
      step("creating",objects.length===arity?"styles":"create");
      return operand;
    }});
    hook(ctx.Temporal[family].prototype,"valueOf",{apply(){assert.fail(path+" unexpected Temporal coercion");}});
    hook(ctx.Array.prototype,Symbol.iterator,{apply(fn,self,args) {
      const outer=phase==="styles";
      if(!outer&&self!==out) return Reflect.apply(fn,self,args);
      if(outer) {
        step("styles","advance");
        assert.deepEqual(Array.from({length:self.length},(_,i)=>self[i]),styles,path);
      } else {
        step("parts","next");
        reads=0;
      }
      assert.equal(args.length,0,path);
      const iter=Reflect.apply(fn,self,args);
      const original=iter.next;
      Object.defineProperty(iter,"next",{configurable:true,value:function(...xs) {
        assert.equal(this,iter,path);
        assert.equal(xs.length,0,path);
        const result=Reflect.apply(original,this,xs);
        const i=outer?index:reads;
        const length=outer?styles.length:refParts.length;
        assert.equal(result.done,i===length,path);
        assert.equal(result.value,self[i],path);
        if(outer) step("advance",result.done?"closed":"formatter");
        else if(result.done) {
          step("next","complete");
          complete();
        } else step("next","part");
        return result;
      }});
      return iter;
    }});
    hook(ctx.Intl,"DateTimeFormat",{construct(fn,args,target) {
      step("formatter","creatingFormatter");
      assert.equal(target,ctx.Intl.DateTimeFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],locale,path);
      const options=args[1];
      fresh(options);
      assert.equal(Object.getPrototypeOf(options),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(options),["timeZoneName"],path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(options,"timeZoneName"),field(styles[index]),path);
      dtf=Reflect.construct(fn,args,target);
      fresh(dtf);
      assert.equal(Object.getPrototypeOf(dtf),DF.prototype,path);
      local(dtf,path);
      step("creatingFormatter",parts?"format":"utc");
      return dtf;
    }});
    if(!parts) {
      hook(ctx.Date,"UTC",{apply(fn,self,args) {
        step("utc","ordinary");
        assert.equal(self,ctx.Date,path);
        assert.deepEqual(Array.from(args),def.reference,path);
        const n=Reflect.apply(fn,self,args);
        assert.equal(n,ref,path);
        return n;
      }});
      hook(DF.prototype,"formatToParts",{apply(fn,self,args) {
        step("ordinary","find");
        assert.equal(self,dtf,path);
        assert.deepEqual(Array.from(args),[ref],path);
        ordinary=Reflect.apply(fn,self,args);
        assert.deepEqual(entries(ctx,ordinary,false,path,fresh),base[index],path);
        return ordinary;
      }});
      hook(ctx.Array.prototype,"find",{apply(fn,self,args) {
        step("find","search");
        assert.equal(self,ordinary,path);
        assert.equal(args.length,1,path);
        const expected=base[index].findIndex(x=>x.type==="timeZoneName");
        let calls=0;
        const callback=new Proxy(args[0],{apply(target,receiver,values) {
          assert.equal(values.length,3,path);
          assert.equal(values[0],self[calls],path);
          assert.equal(values[1],calls,path);
          assert.equal(values[2],self,path);
          const hit=Reflect.apply(target,receiver,values);
          assert.equal(hit,calls===expected,path);
          ++calls;
          return hit;
        }});
        const chosen=Reflect.apply(fn,self,[callback]);
        assert.equal(calls,expected+1,path);
        assert.equal(chosen,ordinary[expected],path);
        step("search",name==="format"?"getter":"format");
        return chosen;
      }});
      hook(ctx.String.prototype,"indexOf",{apply(fn,self,args) {
        step("index","position");
        assert.equal(self,text,path);
        assert.deepEqual(Array.from(args),[base[index].find(x=>x.type==="timeZoneName").value],path);
        const where=Reflect.apply(fn,self,args);
        assert.equal(where,-1,path);
        return where;
      }});
      hook(ctx.assert,"sameValue",{apply(fn,self,args) {
        assert.equal(self,ctx.assert,path);
        if(phase==="typeof") {
          assert.deepEqual(Array.from(args),["string","string","can format a "+family+" with timeZoneName = "+styles[index]],path);
          step("typeof","index");
        } else {
          const display=base[index].find(x=>x.type==="timeZoneName").value;
          assert.deepEqual(Array.from(args),[-1,-1,'"'+text+'" should not include '+display],path);
          step("position","complete");
          complete();
        }
        ++count;
        return Reflect.apply(fn,self,args);
      }});
    } else {
      hook(ctx.Array,"isArray",{apply(fn,self,args) {
        step("array","isArray");
        assert.equal(self,ctx.Array,path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],out,path);
        return Reflect.apply(fn,self,args);
      }});
      hook(ctx,"assert",{apply(fn,self,args) {
        step("isArray","parts");
        assert.deepEqual(Array.from(args),[true,"can format a "+family+" with timeZoneName = "+styles[index]],path);
        ++count;
        return Reflect.apply(fn,self,args);
      }});
      hook(ctx.assert,"notSameValue",{apply(fn,self,args) {
        step("part","next");
        assert.equal(self,ctx.assert,path);
        assert.deepEqual(Array.from(args),[refParts[reads].type,"timeZoneName",
          "formatting a "+family+" with timeZoneName = "+styles[index]+" should not print a time zone"],path);
        ++reads;
        ++count;
        return Reflect.apply(fn,self,args);
      }});
    }
    if(name==="format") {
      const d=Object.getOwnPropertyDescriptor(DF.prototype,name);
      Object.defineProperty(DF.prototype,name,{...d,get:new Proxy(d.get,{apply(fn,self,args) {
        step("getter","format");
        assert.equal(self,dtf,path);
        assert.equal(args.length,0,path);
        return new Proxy(Reflect.apply(fn,self,args),{apply:invoke});
      }})});
      undo.unshift(()=>Object.defineProperty(DF.prototype,name,d));
    } else hook(DF.prototype,name,{apply:invoke});
    assert.equal(script.runInContext(ctx,{timeout:3500}),undefined,path);
    assert.equal(index,styles.length,path);
    assert.equal(phase,"closed",path);
    assert.equal(count,assertions,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
