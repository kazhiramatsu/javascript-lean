import assert from "node:assert/strict";
import test from "node:test";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { inspectIteratorMember, validateIteratorProposal } from "./iterator-proposals.mjs";

test("a missing property and a non-constructible function can both throw on new",()=>{
  const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
  const evalIn=text=>new Script(text).runInContext(ctx,{timeout:1000});
  const member=()=>inspectIteratorMember(ctx,"sample","probe");
  assert.equal(member(),false);
  const fails=()=>assert.throws(()=>evalIn("new Iterator.prototype.sample(1)"),ctx.TypeError);
  fails();
  evalIn("Object.defineProperty(Iterator.prototype, 'sample', {value:({sample(x){}}).sample, writable:true, configurable:true})");
  assert.equal(member(),true);
  fails();
  evalIn("Iterator.prototype.sample=function sample(x){}");
  assert.throws(member);
  evalIn("Iterator.prototype.sample=({sample(x,y){}}).sample");
  assert.throws(member);
  evalIn("delete Iterator.prototype.sample; Object.prototype.sample=undefined");
  assert.throws(member);
});

test("proposal diagnostics bind the harness and feature list to the exact method",()=>{
  const row={path:"test/built-ins/Iterator/prototype/windows/non-constructible.js",
    phase:"positive",type:null,flags:[],modes:["sloppy","strict"],includes:[],
    features:["iterator-chunking","generators"],harness:["assert.js","sta.js"]};
  const profile="iteratorProposalConstruct";
  assert.equal(validateIteratorProposal(row,profile).method,"windows");
  for (const patch of [{features:["iterator-chunking"]},{features:["iterator-chunking","generators","class"]},{modes:["strict"]},
      {includes:["propertyHelper.js"]},{path:row.path.replace("windows","includes")}])
    assert.throws(()=>validateIteratorProposal({...row,...patch},profile));
  assert.throws(()=>validateIteratorProposal(row,"iteratorProposalSurface"));
});
