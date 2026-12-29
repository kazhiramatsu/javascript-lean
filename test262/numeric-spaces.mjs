import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/parseFloat/S15.1.2.3_A2_T10.js",{"sha256":"da05a29687ceeac98fa536c7f1ddb623d91a55331ce582104605315929726aa5","kind":"units","probes":0,"profile":"numericSpaces","name":"parseFloat"}],
  ["test/built-ins/parseFloat/S15.1.2.3_A2_T10_U180E.js",{"sha256":"610d34bede1ea336f63451eee64605c0aec855ce20d20ac562f03675f2bd0c66","kind":"separator","probes":3,"profile":"numericSpaces","name":"parseFloat"}],
  ["test/built-ins/parseInt/S15.1.2.2_A2_T10.js",{"sha256":"a1721a536bde28a9cb316fcc0b6f743e2efc4feb0ec8bbed1ef849b03315d9dd","kind":"units","probes":45,"profile":"numericSpaces","name":"parseInt"}],
  ["test/built-ins/parseInt/S15.1.2.2_A2_T10_U180E.js",{"sha256":"b8dbdee45be6d8d3b76e9fb8c67dc4261fe44341ec74064db1fa86899d7bc4d6","kind":"separator","probes":3,"profile":"numericSpaces","name":"parseInt"}],
  ["test/built-ins/parseInt/S15.1.2.2_A7.1_T1.js",{"sha256":"6b88d2abd964bc90a49d2c921bb02ce43bf8609bde269f76b2505406fe904b1c","kind":"radix","probes":35,"profile":"numericSpaces","name":"parseInt"}],
]);

const profile = "numericSpaces";
const helpers = new Map(scripts);
const gate = pinned(cases,new Map([[profile,{includes:[],modes:["sloppy","strict"],flags:[]}]]),helpers);
export const { verifyEval, permitsEval } = gate;

const units=[0x1680, ...Array.from({length:11},(_,n)=>0x2000+n),0x202f,0x205f,0x3000];
const texts=units.map(x=>String.fromCharCode(x));
const labels=units.map(x=>x.toString(16).toUpperCase());

function expected({kind,name}) {
  const integer=name==="parseInt";
  const suffix=integer?"1":"1.1";
  const number=integer?1:1.1;
  const events=[];
  function call(args,out){ events.push([name,args,out]); }
  function same(n){ events.push(["sameValue",[n,n],undefined]); }
  if (kind==="radix") {
    for(let i=2;i<=36;i++) { call(["$string",i],NaN); same(NaN); }
  } else if (kind==="units") {
    for (const u of texts) {
      for (const m of [1,3]) {
        call([u.repeat(m)+suffix],number);
        call([suffix],number);
        if (integer) same(number);
      }
      call([u],NaN);
      if (integer) events.push(["assert",[true],undefined]);
    }
  } else {
    const u="\u180e";
    for (const text of [u+suffix,u.repeat(3)+suffix,u]) { call([text],NaN); same(NaN); }
  }
  return events;
}

function capture(ctx,path,spec,instrument) {
  const trace=expected(spec);
  let pos=0;
  let assertions=0;
  function track(holder,key) {
    const d=Object.getOwnPropertyDescriptor(holder,key);
    assert.equal(typeof d?.value,"function",path);
    const value=new Proxy(d.value,{
      apply(fn,receiver,args) {
        assert.ok(pos<trace.length,path);
        const [kind,operands,out]=trace[pos++];
        assert.equal(kind,key,path);
        const check=key!==spec.name;
        if (check) {
          assertions++;
          assert.equal(typeof args.at(-1),"string",path);
          if (key==="sameValue") assert.equal(receiver,ctx.assert,path);
        }
        assert.equal(args.length,operands.length+Number(check),path);
        for (let j=0;j<operands.length;j++) assert.equal(args[j],operands[j],path);
        const output=Reflect.apply(fn,receiver,args);
        assert.equal(output,out,path);
        return output;
      }
    });
    Object.defineProperty(holder,key,{...d,value});
  }
  if (instrument) {
    track(ctx,spec.name);
    track(ctx.assert,"sameValue");
    if (spec.kind==="units" && spec.name==="parseInt") track(ctx,"assert");
  }
  return result=>{
    assert.equal(result,undefined,path);
    if (instrument) {
      assert.equal(pos,trace.length,path);
      assert.equal(assertions,spec.probes,path);
    }
    if (spec.kind==="units") {
      assert.deepEqual([...ctx.uspU],texts,path);
      assert.deepEqual([...ctx.uspS],labels,path);
      assert.equal(ctx.index,units.length,path);
      assert.equal(Object.hasOwn(ctx,"n"),spec.name==="parseFloat",path);
      if (spec.name==="parseFloat") assert.equal(ctx.n,NaN,path);
    } else if (spec.kind==="separator") {
      assert.equal(ctx.mongolianVowelSeparator,"\u180e",path);
    } else assert.equal(ctx.i,37,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const guard = gate;
  guard.requireSource(row,spec,source);
  const finish = capture(ctx,row.path,spec,false);
  return result => {
    finish(result);
    guard.trace(row,mode,spec,source,other => capture(other,row.path,spec,true));
  };
}

export const numericSpaces = makeObserver(cases,monitor);
