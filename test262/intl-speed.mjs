import assert from "node:assert/strict";
import { checkSignPieces } from "./intl-sign.mjs";
import { hookNumberUnit,unitOptions } from "./intl-number-unit.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/prototype/format/unit-de-DE.js","db18a49aacbd377ce2b40bf938de02fa42dfb8211892672f8c3d853b8d91b228"],
  ["test/intl402/NumberFormat/prototype/format/unit-en-US.js","7daa9fca8d27ba1a0640bef8de7d39020f1d61e03b8bdfd439453f5021e9e3ee"],
  ["test/intl402/NumberFormat/prototype/format/unit-ko-KR.js","05bddee200faef3bf36e009147abecc10acc6041a406c959eaad2ecc8cab388c"],
  ["test/intl402/NumberFormat/prototype/formatToParts/unit-de-DE.js","5fbf1e71cb79847c77935ae2180aa029c1138934394963566322a706385bcffe"],
  ["test/intl402/NumberFormat/prototype/formatToParts/unit-en-US.js","e08b192c327d5bcb73e5b9316f169da33d2175563a5134b7d7ff1a9d07cd81b5"],
  ["test/intl402/NumberFormat/prototype/formatToParts/unit-ko-KR.js","676e6baeab7b32184724d107702dd31656b7624f8910742f9d004e55202815a6"],
  ["test/intl402/NumberFormat/prototype/formatToParts/unit.js","8a8c1b265493e5682540125a1cab7692a0bb4f8be246957836ed4b211705f617"]
]);
const meter=path=>path.endsWith("/unit.js");
const parts=path=>path.includes("/formatToParts/");
export const intlSpeedSite=path=>paths.has(path);
export const intlSpeedProfile=path=>!paths.has(path)?undefined:
  meter(path)?"intlSpeedMeter":parts(path)?"intlSpeedParts":"intlSpeed";
export function intlSpeedMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlSpeedProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],["Intl.NumberFormat-unified"],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

const widths=["short","narrow","long"];
const values=[-987,-0.001,-0,0,0.001,987];
const text=ps=>ps.map(([_,s])=>s).join("");
const label=w=>({style:"unit",unit:"kilometer-per-hour",unitDisplay:w});
const standalone=w=>({style:"unit",unit:"meter",unitDisplay:w});

function explain(plan,w,x) {
  const {locale,unit,gaps}=plan;
  const ps=[];
  const put=(type,s)=>{if(s) ps.push([type,s]);};
  const [whole,decimal]=String(Math.abs(x)).split(".");
  const wide=w==="long",one=Math.abs(x)===1;
  let head="",tail="km/h",before="",after="";
  if(unit==="meter") {
    if(w!=="narrow") after=" ";
    tail=wide?(one?"meter":"meters"):"m";
  } else if(locale==="de-DE") {
    after=" ";
    if(wide) tail="Kilometer pro Stunde";
  } else if(locale==="en-US") {
    if(w!=="narrow") after=" ";
    if(wide) tail=one?"kilometer per hour":"kilometers per hour";
  } else if(locale==="ko-KR") {
    if(wide) {head="시속";before=" ";tail="킬로미터";}
  } else {
    assert.ok(locale==="ja-JP"||locale==="zh-TW");
    const ja=locale==="ja-JP";
    after=gaps[w].suffix;
    if(wide) {
      before=gaps[w].prefix;
      head=ja?"時速":"每小時";
      tail=ja?"キロメートル":"公里";
    } else if(!ja) tail="公里/小時";
  }
  put("unit",head);
  put("literal",before);
  if(x<0||Object.is(x,-0)) put("minusSign","-");
  put("integer",whole);
  if(decimal) {
    put("decimal",locale==="de-DE"?",":".");
    put("fraction",decimal);
  }
  put("literal",after);
  put("unit",tail);
  return ps;
}

function resolved(nf,plan,w,path) {
  const o=nf.resolvedOptions();
  assert.deepEqual([o.locale,o.style,o.unit,o.unitDisplay,o.numberingSystem,o.minimumIntegerDigits,
    o.minimumFractionDigits,o.maximumFractionDigits,o.signDisplay,o.roundingMode,o.notation],
    [plan.locale,"unit",plan.unit,w,"latn",1,0,3,"auto","halfExpand","standard"],path);
}

export function speedPlan(ctx,path,gaps=null) {
  const locale=meter(path)?"en-US":path.slice(-8,-3);
  const plan={locale,gaps,unit:meter(path)?"meter":"kilometer-per-hour",
    parts:parts(path),count:0};
  const C=ctx.Intl.NumberFormat;
  for(const w of widths) {
    const nf=new C(locale,meter(path)?standalone(w):label(w));
    resolved(nf,plan,w,path);
    for(const x of [-38.125,17]) {
      const expected=explain(plan,w,x);
      checkSignPieces(ctx,nf.formatToParts(x),expected,path);
      assert.equal(nf.format(x),text(expected),path);
    }
    for(const x of values) {
      plan.count+=meter(path)?2:plan.parts?3+explain(plan,w,x).length*2:1;
    }
  }
  return plan;
}

export function preflightIntlSpeed(ctx,path) {
  assert.ok(paths.has(path),path);
  return speedPlan(ctx,path).count;
}

function events(plan) {
  const todo=[];
  const mark=(...xs)=>todo.push(xs);
  const same=(x,...msg)=>mark("assert",x,x,...msg);
  if(plan.gaps) {
    for(const w of widths) {
      mark("helper",w);
      mark("ctor",w);
      mark("parts",w,1);
      mark("separators",w);
    }
  }
  if(plan.unit==="meter") {
    for(const w of widths) {
      mark("ctor",w);
      for(const x of values) {
        const ps=explain(plan,w,x);
        mark("parts",w,x);
        mark("map");
        mark("join");
        mark("getter");
        mark("format",w,x);
        same(text(ps));
        mark("some");
        same(true);
      }
    }
  } else for(const x of values) {
    mark("entries",x);
    for(const w of widths) {
      const ps=explain(plan,w,x);
      mark("ctor",w);
      if(plan.parts) {
        mark("parts",w,x);
        const msg=plan.gaps?String(x)+" "+w:"undefined";
        same(true,msg+": expected is Array");
        same(true,msg+": actual is Array");
        same(ps.length,msg+": length");
        ps.forEach(([k,v],i)=>{
          same(k,msg+": parts["+i+"].type");
          same(v,msg+": parts["+i+"].value");
        });
      } else {
        mark("getter");
        mark("format",w,x);
        same(text(ps));
      }
    }
  }
  return todo;
}

export function traceSpeedPlan(ctx,script,path,plan) {
  const undo=[],work=events(plan);
  const hook=(o,k,handler)=>hookNumberUnit(undo,o,k,handler,path);
  const ctor=ctx.Intl.NumberFormat,proto=ctor.prototype;
  const captured=new Set(),allocated=new Set(),seenParts=new Set();
  let step=0,checks=0,current,mode,cache,latest,mapped;
  function pop(expected) {
    const row=work[step++];
    assert.equal(row?.[0],expected,path+" event "+step);
    return row.slice(1);
  }
  const event=(name,...xs)=>assert.deepEqual(xs,pop(name),path+" "+name);
  function distinct(v) { assert.ok(!allocated.has(v),path);allocated.add(v); }
  function sameRealm(a) { assert.equal(Object.getPrototypeOf(a),ctx.Array.prototype,path); }
  try {
    if(plan.gaps) hook(ctx,"getUnitSeparators",{apply(fn,self,args) {
      const [w]=pop("helper");
      assert.deepEqual(Array.from(args),[plan.locale,w],path);
      const out=Reflect.apply(fn,self,args);
      event("separators",w);
      distinct(out);
      assert.equal(Object.getPrototypeOf(out),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(out),["prefix","suffix"],path);
      for(const k of ["prefix","suffix"]) assert.deepEqual(Object.getOwnPropertyDescriptor(out,k),
        {value:plan.gaps[w][k],writable:true,enumerable:true,configurable:true},path);
      return out;
    }});
    if(plan.unit!=="meter") hook(ctx.Object,"entries",{apply(fn,self,args) {
      const [x]=pop("entries");
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      const table=args[0];
      distinct(table);
      assert.equal(Object.getPrototypeOf(table),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(table),widths,path);
      const out=Reflect.apply(fn,self,args);
      sameRealm(out);
      assert.equal(out.length,3,path);
      distinct(out);
      for(let j=0;j<3;j++) {
        const w=widths[j], pair=out[j];
        sameRealm(pair);
        distinct(pair);
        assert.equal(pair.length,2,path);
        assert.equal(pair[0],w,path);
        assert.equal(pair[1],table[w],path);
        const expected=explain(plan,w,x);
        if(plan.parts) checkSignPieces(ctx,pair[1],expected,path);
        else assert.equal(pair[1],text(expected),path);
      }
      return out;
    }});
    hook(ctx.Intl,"NumberFormat",{construct(fn,args,target) {
      const [w]=pop("ctor");
      assert.equal(target,ctx.Intl.NumberFormat,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],plan.locale,path);
      distinct(args[1]);
      const opt=plan.unit==="meter"?standalone(w):label(w);
      const {options,check}=unitOptions(ctx,path,args[1],opt);
      const nf=Reflect.construct(fn,[plan.locale,options],target);
      check();
      distinct(nf);
      assert.equal(Object.getPrototypeOf(nf),proto,path);
      resolved(nf,plan,w,path);
      current=nf;
      mode=w;
      cache=undefined;
      return nf;
    }});
    const d=Object.getOwnPropertyDescriptor(proto,"format");
    Object.defineProperty(proto,"format",{...d,get:new Proxy(d.get,{apply(fn,self,args) {
      event("getter");
      assert.equal(self,current,path);
      assert.equal(args.length,0,path);
      const bound=Reflect.apply(fn,self,args);
      if(!cache) {
        assert.ok(!captured.has(bound),path);
        captured.add(bound);
        cache=bound;
      }
      assert.equal(cache,bound,path);
      return new Proxy(bound,{apply(fn,receiver,argv) {
        event("format",mode,...argv);
        assert.equal(receiver,current,path);
        const label=Reflect.apply(fn,receiver,argv);
        assert.equal(label,text(explain(plan,mode,argv[0])),path);
        return label;
      }});
    }})});
    undo.unshift(()=>Object.defineProperty(proto,"format",d));
    hook(proto,"formatToParts",{apply(fn,self,args) {
      event("parts",mode,...args);
      assert.equal(self,current,path);
      const out=Reflect.apply(fn,self,args);
      checkSignPieces(ctx,out,explain(plan,mode,args[0]),path,seenParts);
      latest=out;
      return out;
    }});
    if(plan.unit==="meter") {
      for(const k of ["map","some"]) hook(ctx.Array.prototype,k,{apply(fn,self,args) {
        if(self!==latest) return Reflect.apply(fn,self,args);
        event(k);
        assert.equal(args.length,1,path);
        let i=0;
        const cb=new Proxy(args[0],{apply(target,thisArg,params) {
          const part=latest[i];
          assert.equal(params.length,3,path);
          assert.equal(params[0],part,path);
          assert.equal(params[1],i++,path);
          assert.equal(params[2],latest,path);
          const r=Reflect.apply(target,thisArg,params);
          assert.equal(r,k==="map"?part.value:part.type==="unit",path);
          return r;
        }});
        const output=Reflect.apply(fn,self,[cb]);
        if(k==="some") {
          assert.equal(output,true,path);
          assert.equal(i,Array.from(latest).findIndex(p=>p.type==="unit")+1,path);
        } else {
          sameRealm(output);
          assert.equal(i,latest.length,path);
          assert.deepEqual(Array.from(output),Array.from(latest,p=>p.value),path);
          mapped=output;
        }
        return output;
      }});
      hook(ctx.Array.prototype,"join",{apply(fn,self,args) {
        if(self!==mapped) return Reflect.apply(fn,self,args);
        event("join");
        assert.deepEqual(Array.from(args),[""],path);
        const output=Reflect.apply(fn,self,args);
        assert.equal(output,Array.from(mapped).join(""),path);
        return output;
      }});
    }
    hook(ctx.assert,"sameValue",{apply(fn,self,args) {
      event("assert",...args);
      assert.equal(self,ctx.assert,path);
      const result=Reflect.apply(fn,self,args);
      checks++;
      return result;
    }});
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(step,work.length,path);
    assert.equal(checks,plan.count,path);
    return checks;
  } finally {
    for(const restore of undo) restore();
  }
}
export function traceIntlSpeed(ctx,script,path) {
  assert.ok(paths.has(path),path);
  return traceSpeedPlan(ctx,script,path,speedPlan(ctx,path));
}
