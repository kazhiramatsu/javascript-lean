import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";
import {plainEnglish,hookPlainNumber} from "./intl-plain-number.mjs";

const paths=new Map([
  ["test/intl402/NumberFormat/prototype/format/format-non-finite-numbers.js","d37475e538abbdbdb1e40be2d8a847ea001b49bcbb0f6e217d45de35de513ff1"],
  ["test/intl402/NumberFormat/prototype/format/value-arg-coerced-to-number.js","ea63086f5119313b4caaa2e04c412b236cd7151a8d4448995cfdd23bf9c6f57d"]
]);
const nonfinite=path=>path.endsWith("/format-non-finite-numbers.js");
export const intlPlainSpecialSite=path=>paths.has(path);
export const intlPlainSpecialProfile=path=>paths.has(path)?"intlPlainSpecial":undefined;
export function intlPlainSpecialMetadata(row,profile) {
  const {path}=row;
  assert.ok(paths.has(path),path);
  assert.equal(profile,intlPlainSpecialProfile(path),path);
  assert.equal(row.sha256,paths.get(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export function preflightIntlPlainSpecial(ctx,path) {
  assert.ok(paths.has(path),path);
  plainEnglish(ctx,path);
  const fmt=new ctx.Intl.NumberFormat();
  const probes=nonfinite(path)?[[NaN,"NaN"],[Infinity,"∞"],[-Infinity,"-∞"]]:[[NaN,"NaN"]];
  for(const [value,label] of probes)
    assert.equal(Array.from(fmt.formatToParts(value),x=>x.value).join(""),label,path);
  if(!nonfinite(path)) {
    for(const k in new ctx.Array()) assert.fail(path+" inherited key "+k);
    assert.equal(ctx.Object.prototype[ctx.Symbol.toPrimitive],undefined,path);
  }
  return nonfinite(path)?6:5;
}

// The original spells historical ranges. Validate the actual no-flags
// alternatives in the constructor argument, without consulting newer
// Unicode property tables or interpreting surrogate halves as code points.
function pattern(text,path) {
  assert.equal(typeof text,"string",path);
  assert.ok(text.startsWith(".*(")&&text.endsWith(")"),path);
  const branches=text.slice(3,-1).split("|");
  const lead=[undefined,0xd801,0xd804,0xd805,0xd835];
  const counts=[35,1,4,1,1];
  assert.equal(branches.length,lead.length,path);
  for(let i=0;i<branches.length;i++) {
    const branch=branches[i], start=i?1:0;
    if(i) assert.equal(branch.charCodeAt(0),lead[i],path);
    assert.equal(branch[start],"[",path);
    assert.equal(branch.at(-1),"]",path);
    const ranges=branch.slice(start+1,-1);
    assert.equal(ranges.length,3*counts[i],path);
    for(let j=0;j<ranges.length;j+=3) {
      const lo=ranges.charCodeAt(j),hi=ranges.charCodeAt(j+2);
      assert.equal(ranges[j+1],"-",path);
      assert.ok(lo<=hi,path);
      if(i) assert.ok(0xdc00<=lo&&hi<=0xdfff,path);
      else for(const c of "NaN-∞") assert.ok(c.charCodeAt(0)<lo||hi<c.charCodeAt(0),path);
    }
  }
}

const object=Symbol("valueOf object");
function events(path) {
  const xs=[];
  const call=(x,y)=>xs.push(["get"],["call",x],["out",y]);
  if(nonfinite(path)) {
    xs.push(["pattern"],["new"]);
    call(NaN,"NaN");call(Infinity,"∞");call(-Infinity,"-∞");
    xs.push(["notSameValue","NaN","∞"],["notSameValue","NaN","-∞"],["notSameValue","∞","-∞"]);
    for(const s of ["NaN","∞","-∞"]) xs.push(["test",s],["sameValue",false,false]);
    return xs;
  }
  xs.push(["new"]);
  const inputs=[undefined,null,true,"0.6666666",object];
  const answers=["NaN","0","1","0.667","0.123"];
  for(let i=0;i<inputs.length;i++) {
    const input=inputs[i],out=answers[i];
    xs.push(["assignment",i,input]);
    if(input===object) xs.push(["valueOf"]);
    call(input===object?0.1234567:Number(input),out);
    xs.push(["get"],["call",input]);
    if(input===object) xs.push(["valueOf"]);
    xs.push(["out",out]);
    if(input===object) xs.push(["valueOf"]);
    xs.push(["sameValue",out,out]);
  }
  return xs;
}

export function traceIntlPlainSpecial(ctx,script,path) {
  const expected=preflightIntlPlainSpecial(ctx,path),plan=events(path),undo=[];
  let cursor=0,count=0;
  const hook=(o,k,h)=>hookNumberUnit(undo,o,k,h,path);
  const event=(...got)=>assert.deepEqual(got,plan[cursor++],path+" event "+cursor);
  const asInput=x=>x!==null&&typeof x==="object"?object:x;
  try {
    if(nonfinite(path)) {
      let re;
      hook(ctx,"RegExp",{construct(fn,args,target){
        event("pattern");
        assert.equal(args.length,1,path);
        assert.equal(target,ctx.RegExp,path);
        pattern(args[0],path);
        re=Reflect.construct(fn,args,target);
        assert.equal(re.flags,"",path);
        return re;
      }});
      hook(ctx.RegExp.prototype,"test",{apply(fn,self,args){
        if(self!==re) return Reflect.apply(fn,self,args);
        event("test",...args);
        assert.equal(self.lastIndex,0,path);
        const found=Reflect.apply(fn,self,args);
        assert.equal(found,false,path);
        assert.equal(self.lastIndex,0,path);
        return found;
      }});
    } else {
      // The second run observes the assignment before unary plus. The
      // getter returns that same reference for all three coercions.
      let input;
      assert.ok(!Object.hasOwn(ctx,"input"),path);
      Object.defineProperty(ctx,"input",{configurable:true,enumerable:true,
        get(){ return input; },
        set(v) {
          input=v;
          assert.equal(String(Number(ctx.i)),ctx.i,path);
          assert.equal(v,ctx.testData[ctx.i],path);
          event("assignment",Number(ctx.i),asInput(v));
          if(asInput(v)!==object) return;
          assert.deepEqual(Reflect.ownKeys(v),["valueOf"],path);
          assert.equal(Object.getPrototypeOf(v),ctx.Object.prototype,path);
          hook(v,"valueOf",{apply(fn,self,args){
            event("valueOf");
            assert.equal(self,v,path);
            assert.equal(args.length,0,path);
            const result=Reflect.apply(fn,self,args);
            assert.equal(result,"0.1234567",path);
            return result;
          }});
        }
      });
      undo.unshift(()=>Reflect.deleteProperty(ctx,"input"));
    }
    hookPlainNumber(ctx,path,undo,{
      construct(i){ assert.equal(i,0,path); event("new"); return []; },
      get(i){ assert.equal(i,0,path);event("get"); },
      call(i,v){
        assert.equal(i,0,path);
        if(asInput(v)===object) assert.equal(v,ctx.input,path);
        event("call",asInput(v));
        return s=>event("out",s);
      }
    });
    for(const key of ["sameValue","notSameValue"]) {
      hook(ctx.assert,key,{apply(fn,self,args){
        assert.equal(self,ctx.assert,path);
        assert.equal(args.length,3,path);
        assert.equal(typeof args[2],"string",path);
        event(key,args[0],args[1]);
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
        count++;
        return result;
      }});
    }
    assert.equal(script.runInContext(ctx,{timeout:2000}),undefined,path);
    assert.equal(cursor,plan.length,path);
    assert.equal(count,expected,path);
    return count;
  } finally {
    for(const restore of undo) restore();
  }
}
