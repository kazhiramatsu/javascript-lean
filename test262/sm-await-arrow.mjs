import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { bindings, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/async-functions/await-in-arrow-parameters.js",{"sha256":"11b4ed2fa2ca9b8a8434726f9ad1052909e8254d1dc7c3f133f1a2b1fab06709","kind":"arrow","probes":216,"profile":"smAwaitArrow","dynamic":true,"throws":180,"normal":36}],
]);

const permitted=pinned(cases,new Map([["smAwaitArrow",{flags:[],modes:["sloppy","strict"]}]]));
export const permitsEval=(row,profile)=>row.features?.length===0 && permitted.permitsEval(row,profile);
export function verifyEval(row,profile,harness) {
  if (profile!=="smAwaitArrow") return false;
  assert.deepEqual(row.features,[],row.path);
  return permitted.verifyEval(row,profile,harness);
}
import { traceSyntaxErrors } from "./sm-eval-syntax.mjs";

const arrow=(flag,p)=>(flag?"async":"")+"("+p+") => {}";
const rest=(first,name)=>(first?name+", ":"")+"...await";
const form=(asyncFn,param,code)=>(asyncFn?"async ":"")+"function f("+
  (param?"x = "+code+") { }":") { "+code+" }");

function shapeTable() {
  const table=[];
  const modes=[false,true];
  const add=(flag,p,forced=false)=>table.push({code:arrow(flag,p),both:flag||forced});
  for(const outer of modes) add(outer,"a = await/r/g");
  for(const child of modes)
    for(const outer of modes)
      add(outer,"a = "+arrow(child,"b = await/r/g"),child);
  for(const first of modes)
    for(const outer of modes)
      add(outer,rest(first,"a"));
  for(const first of modes)
    for(const outer of modes)
      for(const child of modes)
        add(outer,"a = "+arrow(child,rest(first,"b")),child);
  return table;
}

function labels(table) {
  const list=[];
  for(const {code,both} of table) for(const a of [false,true]) {
    if(!a && !both) continue;
    const name=(a?"AsyncFunction":"Function")+":"+code;
    list.push(name,name);
    for(const p of [false,true]) {
      const text=form(a,p,code);
      list.push("eval:"+text,"indirect eval:"+text);
    }
  }
  return list;
}

function checkF(ctx,path,code) {
  const d=Object.getOwnPropertyDescriptor(ctx,"f");
  if(code===undefined) {
    assert.equal(d,undefined,path);
    return undefined;
  }
  assert.ok(d?.writable && d.enumerable && d.configurable,path);
  assert.equal(typeof d.value,"function",path);
  assert.equal(d.value.name,"f",path);
  assert.equal(d.value.length,0,path);
  assert.equal(Object.getPrototypeOf(d.value),ctx.Function.prototype,path);
  assert.equal(Function.prototype.toString.call(d.value),form(false,true,code),path);
  return d.value;
}

function check(ctx,path,table) {
  const intrinsic=ctx.eval;
  const constructor=ctx.Function;
  const last=table.filter(row=>!row.both).at(-1).code;
  const declarations=["ieval","AsyncFunction","functionContext","assertSyntaxError",
    "assertNoSyntaxError","assertSyntaxErrorAsync","assertSyntaxErrorBoth"];
  for (const x of [...declarations,"f"]) assert.equal(x in ctx,false,path);
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx.eval,intrinsic,path);
    assert.equal(ctx.ieval,intrinsic,path);
    checkF(ctx,path,last);
    assert.equal(ctx.functionContext.Function.constructor,constructor,path);
    assert.equal(ctx.functionContext.AsyncFunction.constructor,ctx.AsyncFunction,path);
    assert.equal(ctx.AsyncFunction.name,"AsyncFunction",path);
    assert.equal(Object.getPrototypeOf(ctx.AsyncFunction),ctx.Function,path);
    const vars=new Map(declarations.map(x=>[x,ctx[x]]));
    bindings(ctx,path,declarations,vars);
    for(const x of declarations.slice(3)) {
      assert.equal(typeof ctx[x],"function",path);
      assert.equal(ctx[x].length,x.endsWith("Async")||x.endsWith("Both")?1:2,path);
    }
  };
}

// Keep both eval references intrinsic. Observe the two ordinary constructor
// calls at the start of each pair and the f left by the previous evaluation.
function constructors(ctx,path,table) {
  const intrinsic=ctx.Function;
  const seen=[];
  const closures=new Set();
  let last,previous;
  ctx.Function=new Proxy(intrinsic,{
    apply(fn,self,args) {
      const index=seen.length;
      const spec=table[Math.floor(index/2)];
      assert.ok(spec,path);
      const parameter=index%2===1;
      assert.equal(self,undefined,path);
      assert.deepEqual([...args],parameter?["x = "+spec.code,""]:[spec.code],path);
      const prior=checkF(ctx,path,last);
      if(parameter || index===0 || table[index/2-1].both) assert.equal(prior,previous,path);
      else assert.notEqual(prior,previous,path);
      previous=prior;
      if(!spec.both && parameter) last=spec.code;
      seen.push(spec.code);
      let out;
      try { out=Reflect.apply(fn,self,args); }
      catch(err) {
        assert.ok(spec.both,path);
        assert.equal(Object.getPrototypeOf(err),ctx.SyntaxError.prototype,path);
        throw err;
      }
      assert.equal(spec.both,false,path);
      assert.equal(out.name,"anonymous",path);
      assert.equal(out.length,0,path);
      assert.equal(Object.getPrototypeOf(out),intrinsic.prototype,path);
      closures.add(out);
      return out;
    }
  });
  return ()=>{
    ctx.Function=intrinsic;
    assert.equal(seen.length,table.length*2,path);
    assert.equal(closures.size,table.filter(x=>!x.both).length*2,path);
    checkF(ctx,path,last);
  };
}

export const smAwaitArrow=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  permitted.requireSource(row,spec,source);
  assert.ok(permitsEval(row,spec.profile),row.path);
  const table=shapeTable();
  const expected=labels(table);
  assert.equal(table.length*12,spec.probes,row.path);
  assert.equal(expected.length,spec.throws,row.path);
  assert.equal(spec.normal+spec.throws,spec.probes,row.path);
  const finish=check(ctx,row.path,table);
  return result=>{
    finish(result);
    permitted.trace(row,mode,spec,source,fresh=>{
      const verify=traceSyntaxErrors(fresh,row.path,expected);
      const called=constructors(fresh,row.path,table);
      const done=check(fresh,row.path,table);
      return answer=>{
        called();
        verify();
        done(answer);
      };
    });
  };
});
