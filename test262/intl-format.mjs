import assert from "node:assert/strict";
import { hookNumberUnit } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/BigInt/prototype/toLocaleString/returns-same-results-as-NumberFormat.js","365be254bd8e060d71d5c9d8da6b0cf1635c6d60523f79d95c74ef1ae3644345"],
  ["test/intl402/Number/prototype/toLocaleString/returns-same-results-as-NumberFormat.js","2877fcfa5409bfd73268aa60b4c81a0d4d803e10f2c2036ee0f759b0b4634d2d"],
  ["test/intl402/NumberFormat/prototype/format/bound-to-numberformat-instance.js","f3545e7700729e97d2a090f94e60be6b3d63caa35acfe9753789778880e220a9"]
]);
export const intlFormatSite=path=>paths.has(path);
export function intlFormatProfile(path) {
  if(!paths.has(path)) return;
  if(path.includes("/BigInt/")) return "intlFormatBig";
  if(path.includes("/Number/")) return "intlFormatMap";
  return "intlFormatBound";
}
export function intlFormatMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlFormatProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  const includes=profile==="intlFormatMap"?["compareArray.js"]:[];
  const features=profile==="intlFormatBig"?["BigInt"]:[];
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],features,includes,["assert.js","sta.js",...includes],["sloppy","strict"]],path);
}

function matrix(path) {
  const profile=intlFormatProfile(path);
  assert.ok(profile,path);
  const big=profile==="intlFormatBig",map=profile==="intlFormatMap";
  const n=12344501n*10n**27n;
  const values=big?[0n,0n,1n,-1n,123n,-123n,12345n,-12345n,n,-n]:
    [0,-0,1,-1,5.5,123,-123,-123.45,123.44501,1234e-6,
      -123e-11,123e-32,1.2,12344501e-16,123445.01,Number(n),-Number(n),Infinity,-Infinity,NaN];
  const locales=[undefined,...["de","th-u-nu-thai","en","ja-u-nu-jpanfin","ar-u-nu-arab"].map(x=>[x])];
  const options=[undefined,{style:"percent"},...["EUR","IQD","KMF","CLF"].map(currency=>
    ({style:"currency",currency,currencyDisplay:"symbol"})),
    {useGrouping:false,minimumIntegerDigits:3,minimumFractionDigits:1,maximumFractionDigits:3}];
  const rows=[];
  for(let i=0;i<locales.length;i++) for(let j=0;j<options.length;j++) {
    rows.push({i,j,locale:locales[i],option:options[j]});
  }
  return {big,map,values,locales,options,rows,count:rows.length*(map?1:values.length)};
}

export function preflightIntlFormat(ctx,path) {
  const {big,map,rows,count}=matrix(path);
  const d=Object.getOwnPropertyDescriptor(ctx.Intl.NumberFormat.prototype,"format");
  assert.equal(typeof d.get,"function",path);
  assert.equal(d.set,undefined,path);
  const seen=new Set();
  for(const {locale,option} of rows) {
    const format=new ctx.Intl.NumberFormat(locale,option);
    const f=format.format;
    assert.equal(typeof f,"function",path);
    assert.equal(f,format.format,path);
    assert.ok(!seen.has(f),path);
    seen.add(f);
    const n=big?9007199254740993n:-0;
    const s=f(n);
    assert.equal(typeof s,"string",path);
    const method=big?ctx.BigInt.prototype.toLocaleString:ctx.Number.prototype.toLocaleString;
    assert.equal(Reflect.apply(method,n,[locale,option]),s,path);
    if(!big&&!map) assert.equal(Reflect.apply(f,undefined,[n]),s,path);
  }
  assert.equal(seen.size,42,path);
  return count;
}

function schedule(m) {
  const events=[];
  const emit=(type,row,k)=>events.push({type,row,k});
  for(const row of m.rows) {
    if(m.big&&row.option) emit("json",row);
    emit("new",row);
    if(!m.big) emit("get",row);
    for(let k=0;k<m.values.length;k++) {
      if(!m.map) emit("get",row);
      emit(m.map?"callback":"method",row,k);
      if(!m.map) {
        emit(m.big?"locale":"detached",row,k);
        if(!m.big&&row.option) emit("json",row);
        emit("sameValue",row,k);
      }
    }
    if(m.map) {
      for(let k=0;k<m.values.length;k++) emit("locale",row,k);
      if(row.option) emit("json",row);
      emit("compareArray",row);
    }
  }
  return events;
}

// Observe the unmodified source in a separate realm. Compare every
// value to the paired call and each result's own element descriptors.
export function traceIntlFormat(ctx,script,path) {
  const m=matrix(path),events=schedule(m),undo=[];
  const ctor=ctx.Intl.NumberFormat,proto=ctor.prototype;
  const desc=Object.getOwnPropertyDescriptor(proto,"format");
  const usedFunctions=new Set(),usedReceivers=new Set();
  const numbers=()=>m.big?ctx.inputs:ctx.numbers;
  const locales=()=>m.big?ctx.localesInputs:ctx.locales;
  const options=()=>m.big?ctx.optionsInputs:ctx.options;
  let cursor=0,checks=0,constructors=0,calls=0,reads=0,strings=0;
  function next(name) {
    const e=events[cursor++];
    assert.ok(e,path+" unexpected "+name);
    assert.equal(e.type,name,path+" event "+cursor);
    return e;
  }
  function pairArgs(row,args) {
    assert.equal(args.length,2,path);
    assert.equal(args[0],locales()[row.i],path);
    assert.equal(args[1],options()[row.j],path);
    if(row.locale) assert.deepEqual(Array.from(args[0]),row.locale,path);
    else assert.equal(args[0],undefined,path);
    if(row.option) {
      assert.equal(Object.getPrototypeOf(args[1]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(args[1]),Object.keys(row.option),path);
      for(const [k,v] of Object.entries(row.option)) assert.equal(args[1][k],v,path);
    } else assert.equal(args[1],undefined,path);
  }
  function dense(actual,expected) {
    assert.ok(Array.isArray(actual),path);
    assert.equal(actual.length,m.values.length,path);
    assert.equal(Object.getPrototypeOf(actual),ctx.Array.prototype,path);
    assert.deepEqual(Array.from(actual),expected,path);
    for(let i=0;i<m.values.length;i++)
      assert.deepEqual(Object.getOwnPropertyDescriptor(actual,i),
        {value:expected[i],enumerable:true,writable:true,configurable:true},path);
  }
  function capture(target,row) {
    return new Proxy(target,{apply(fn,self,args) {
      const type=m.map?"callback":self===undefined?"detached":"method";
      const e=next(type);
      assert.equal(e.row,row,path);
      assert.equal(self,type==="method"?row.format:undefined,path);
      assert.equal(args.length,m.map?3:1,path);
      assert.equal(args[0],m.values[e.k],path);
      if(m.map) {
        assert.equal(args[1],e.k,path);
        assert.equal(args[2],numbers(),path);
      }
      const out=Reflect.apply(fn,self,args);
      assert.equal(typeof out,"string",path);
      if(type==="detached") {
        assert.equal(out,row.left[e.k],path);
        row.right.push(out);
      } else row.left.push(out);
      calls++;
      return out;
    }});
  }
  try {
    hookNumberUnit(undo,ctx.JSON,"stringify",{apply(fn,self,args) {
      const {row}=next("json");
      assert.equal(self,ctx.JSON,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],options()[row.j],path);
      const s=Reflect.apply(fn,self,args);
      assert.equal(s,JSON.stringify(row.option),path);
      strings++;
      return s;
    }},path);
    hookNumberUnit(undo,ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      const {row}=next("new");
      pairArgs(row,args);
      assert.equal(target,ctx.Intl.NumberFormat,path);
      const obj=Reflect.construct(fn,args,target);
      assert.equal(Object.getPrototypeOf(obj),proto,path);
      assert.ok(!usedReceivers.has(obj),path);
      usedReceivers.add(obj);
      Object.assign(row,{format:obj,left:[],right:[]});
      constructors++;
      return obj;
    }},path);
    Object.defineProperty(proto,"format",{...desc,get:new Proxy(desc.get,{apply(fn,self,args) {
      const {row}=next("get");
      assert.equal(args.length,0,path);
      assert.equal(self,row.format,path);
      const bound=Reflect.apply(fn,self,args);
      assert.equal(typeof bound,"function",path);
      if(!row.bound) {
        assert.ok(!usedFunctions.has(bound),path);
        usedFunctions.add(bound);
        row.bound=bound;
        row.callback=capture(bound,row);
      } else assert.equal(bound,row.bound,path);
      reads++;
      return row.callback;
    }})});
    undo.unshift(()=>Object.defineProperty(proto,"format",desc));
    hookNumberUnit(undo,m.big?ctx.BigInt.prototype:ctx.Number.prototype,"toLocaleString",
      {apply(fn,self,args) {
        const {row,k}=next("locale");
        pairArgs(row,args);
        assert.equal(self,m.values[k],path);
        const out=Reflect.apply(fn,self,args);
        assert.equal(out,row.left[k],path);
        row.right.push(out);
        return out;
      }},path);
    const method=m.map?"compareArray":"sameValue";
    hookNumberUnit(undo,ctx.assert,method,{apply(fn,self,args) {
      const {row,k}=next(method);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      if(m.map) {
        assert.notEqual(args[0],args[1],path);
        dense(args[0],row.right);
        dense(args[1],row.left);
      } else {
        assert.equal(args[0],m.big?row.right[k]:row.left[k],path);
        assert.equal(args[1],m.big?row.left[k]:row.right[k],path);
      }
      assert.equal(typeof args[2],"string",path);
      assert.ok(args[2].includes(String(row.locale)),path);
      assert.ok(args[2].includes(row.option?JSON.stringify(row.option):"undefined"),path);
      const out=Reflect.apply(fn,self,args);
      checks++;
      return out;
    }},path);
    assert.equal(script.runInContext(ctx,{timeout:6000}),undefined,path);
    assert.equal(cursor,events.length,path);
    assert.deepEqual(Array.from(numbers()),m.values,path);
    assert.equal(locales().length,m.locales.length,path);
    assert.equal(options().length,m.options.length,path);
    assert.equal(constructors,42,path);
    assert.equal(usedFunctions.size,42,path);
    assert.equal(reads,m.map?42:m.big?420:882,path);
    assert.equal(calls,m.map?840:m.big?420:1680,path);
    assert.equal(strings,m.big||m.map?36:720,path);
    assert.equal(checks,m.count,path);
    return checks;
  } finally {
    for(const restore of undo) restore();
  }
}
