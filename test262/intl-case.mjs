import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { hookNumberUnit } from "./intl-number-unit.mjs";
import { defaultCaseReference } from "./string-locale-unicode.mjs";

const paths=new Map([
  ["test/intl402/String/prototype/toLocaleLowerCase/capital_I_with_dot.js","2adda900ead5e53c0e2c70ea2e00207908f0a6c7984460dcda61fe2f7f339d17"],
  ["test/intl402/String/prototype/toLocaleLowerCase/special_casing_Azeri.js","c9c56f6359abaa9c30d4e92910b73f052d035de16c26f73ce8f54b7f5d7e17a1"],
  ["test/intl402/String/prototype/toLocaleLowerCase/special_casing_Lithuanian.js","dc0fa824945c5c2a0e1c0686c648200c15037ba1da81b95d6a9cd6a3693d44a9"],
  ["test/intl402/String/prototype/toLocaleLowerCase/special_casing_Turkish.js","276569cd4105ae12b2211312e004923e42abeacac8474cb1782f621282b714f3"],
  ["test/intl402/String/prototype/toLocaleUpperCase/special_casing_Azeri.js","c5511c86cddf5f8d638b4f0665fcadc13740df9558d661aa4217ad556517c33f"],
  ["test/intl402/String/prototype/toLocaleUpperCase/special_casing_Turkish.js","a01f0f1ff3a525b2415617d9c5c73606d03fd3c4f0d95896c2c5e8e0e336890f"]
]);
export const intlCaseSite=path=>paths.has(path);
export const intlCaseProfile=path=>paths.has(path)?"intlCase":undefined;
export function intlCaseMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,"intlCase",path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

function table(name,hash) {
  const source=readFileSync(new URL("../lean/"+name+".lean",import.meta.url),"utf8");
  assert.equal(createHash("sha256").update(source).digest("hex"),hash,name);
  return source;
}
let saved;
function tables() {
  if(saved) return saved;
  const source=table("ObjectStringNormalizeCombining",
    "3c69c55f6680c85415233efdee8b385da0d63263ebe8d9c7f2ee096d02df8fb2");
  const classes=new Map();
  for(const [,lo,hi,start,alt] of source.matchAll(/\(\.node (\d+) (\d+) (\d+) (true|false) \[\]/g)) {
    for(let n=+lo;n<=+hi;n+=alt==="true"?2:1) classes.set(n-0x110000,+start+n-lo);
  }
  assert.equal(classes.size,968);
  const properties=table("RegExpPropertyData10",
    "36c306550438b393c07c7f3648ec4b6593a27f172dd04b12808b806caf79d395");
  const entry=properties.slice(properties.indexOf("def item433"),properties.indexOf("def item434"));
  assert.ok(entry.includes('"Soft_Dotted"'));
  const dotted=new Set();
  for (const [,lo,hi] of entry.matchAll(/\(\.node (\d+) (\d+)/g))
    for(let n=+lo;n<=+hi;n++) dotted.add(n);
  assert.equal(dotted.size,50);
  saved={classes,dotted};
  return saved;
}
export const softDottedPoints=()=>new Set(tables().dotted);

export function intlCaseReference(lang,direction,input) {
  assert.ok(["az","tr","lt","und"].includes(lang));
  assert.ok(direction==="lower"||direction==="upper");
  const {classes,dotted}=tables(), ccc=n=>classes.get(n)??0;
  const points=Array.from(input,s=>s.codePointAt(0));
  function near(i,delta,p) {
    for(let j=i+delta;j>=0&&j<points.length;j+=delta) {
      const x=points[j];
      if (p(x)) return true;
      if (ccc(x)===0||ccc(x)===230) break;
    }
    return false;
  }
  if(lang==="und") return defaultCaseReference(direction,input);
  return points.map((cp,i)=>{
    if(lang==="lt") {
      if(direction==="upper") {
        if(cp===0x307&&near(i,-1,x=>dotted.has(x))) return "";
      } else {
        if(cp===0xcc) return "i\u0307\u0300";
        if(cp===0xcd) return "i\u0307\u0301";
        if(cp===0x128) return "i\u0307\u0303";
        if([0x49,0x4a,0x12e].includes(cp)&&near(i,1,x=>ccc(x)===230))
          return String.fromCodePoint(cp===0x12e?0x12f:cp+32,0x307);
      }
    } else if(direction==="upper") {
      if(cp===0x69) return "\u0130";
    } else {
      if(cp===0x130) return "i";
      if(cp===0x307&&near(i,-1,x=>x===0x49)) return "";
      if(cp===0x49&&!near(i,1,x=>x===0x307)) return "\u0131";
    }
    // The supported observations have no contextual final sigma.
    assert.notEqual(cp,0x3a3);
    return defaultCaseReference(direction,String.fromCodePoint(cp));
  }).join("");
}

function schedule(path) {
  assert.ok(paths.has(path),path);
  const dir=path.includes("/toLocaleLowerCase/")?"lower":"upper";
  const lang=path.endsWith("_Lithuanian.js")?"lt":path.endsWith("_Turkish.js")?"tr":
    path.endsWith("_Azeri.js")?"az":"und";
  const below="\u{101fd}", above="\u{1d185}";
  let inputs;
  if(lang==="und") inputs=["\u0130"];
  else if(lang==="lt") {
    inputs=["\u0300",above,"\u0325\u0300",below+"\u0300","\u0325"+above,below+above,
      "A\u0300","A"+above].flatMap(t=>["I","J","\u012e"].map(x=>x+t));
    inputs.push("\u00cc","\u00cd","\u0128");
  } else if(dir==="upper") inputs=["\u0130","I","i","\u0131"];
  else inputs=["\u0130","","\u0323",below,"A","\u0300",above].map((m,i)=>i?"I"+m+"\u0307":m)
    .concat(["I","i","\u0131"]);
  return inputs.map(input=>({dir,lang,input,output:intlCaseReference(lang,dir,input)}));
}
const method=d=>d==="lower"?"toLocaleLowerCase":"toLocaleUpperCase";

export function preflightIntlCase(ctx,path) {
  const plan=schedule(path);
  assert.ok(plan.length>0);
  for(const {dir,lang,input,output} of plan)
    assert.equal(Reflect.apply(ctx.String.prototype[method(dir)],input,[lang]),output,path+" "+input);
  return plan.length;
}

export function traceIntlCase(ctx,script,path) {
  const plan=schedule(path),undo=[];
  let count=0,awaiting=false,value;
  try {
    for (const dir of ["lower","upper"])
      hookNumberUnit(undo,ctx.String.prototype,method(dir),{apply(fn,self,args) {
        assert.equal(awaiting,false,path);
        const item=plan[count];
        assert.equal(dir,item.dir,path);
        assert.equal(self,item.input,path);
        assert.deepEqual(Array.from(args),[item.lang],path);
        value=Reflect.apply(fn,self,args);
        assert.equal(value,item.output,path);
        awaiting=true;
        return value;
      }},path);
    hookNumberUnit(undo,ctx.assert,"sameValue",{apply(fn,self,args) {
      assert.equal(awaiting,true,path);
      assert.equal(self,ctx.assert,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],value,path);
      assert.equal(args[1],plan[count].output,path);
      assert.equal(typeof args[2],"string",path);
      const out=Reflect.apply(fn,self,args);
      awaiting=false;
      count++;
      return out;
    }},path);
    assert.equal(script.runInContext(ctx,{timeout:2500}),undefined,path);
    assert.equal(count,plan.length,path);
    assert.equal(awaiting,false,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
