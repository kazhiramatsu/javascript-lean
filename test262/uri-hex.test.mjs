import assert from "node:assert/strict";
import { Script } from "node:vm";
import test from "node:test";
import { scriptContext } from "./realm.mjs";
import { installHexTrace } from "./uri-hex.mjs";

const spec={name:"decodeURIComponent",pre:"%2",after:"",kind:"second",probes:65514};
const execute=(ctx,source)=>new Script(source).runInContext(ctx,{timeout:1000});
function setup(decoder) {
  const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
  execute(ctx,`var indexI=0,indexJ=0,result=true,original=new URIError();
    decodeURIComponent=${decoder};`);
  const finish=installHexTrace(ctx,"synthetic",spec);
  return {ctx,finish};
}
const call='decodeURIComponent("%2"+String.fromCharCode(indexJ))';

test("the URI observer rethrows the same error and rejects reuse even across a catch",()=>{
  const limit=Error.stackTraceLimit;
  const {ctx,finish}=setup("()=>{throw original;}");
  const thrown=execute(ctx,"try {"+call+"} catch(e){e}");
  assert.equal(thrown,ctx.original);
  assert.equal(Object.getPrototypeOf(thrown),ctx.URIError.prototype);
  assert.equal(Error.stackTraceLimit,limit);
  assert.throws(finish);
  const second=execute(ctx,"indexJ++; try {"+call+"} catch(e){e.message}");
  assert.equal(second,"reused URIError");
  assert.throws(finish,{actual:"reused URIError"});
});

test("a caught observer failure cannot make a malformed trace pass",()=>{
  for (const [decoder,expr,reason] of [
    ["()=>0",call,"missing URIError"],
    ["()=>{throw new TypeError()}",call,"URIError brand"],
    ["()=>{throw original}",call.replace("%2","%3"),"decoder input"],
    ["()=>{throw original}",call.replace("(indexJ)","(1)"),"code units"],
    ["()=>{throw original}",call.replace("(indexJ)","(indexJ,indexJ)"),"code units"],
    ["()=>{throw original}","indexI=1;"+call,"loop state"],
  ]) {
    const {ctx,finish}=setup(decoder);
    execute(ctx,"try {"+expr+"} catch(e){}");
    assert.throws(finish,{actual:reason});
  }
});
