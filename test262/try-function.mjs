import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/S12.14_A13_T1.js",{"sha256":"172790d3344f6d2b7cdfa73652c789ff28f82b4b68fbcbddfc7af0612e17db60","kind":"catch","calls":4}],
  ["test/language/statements/try/S12.14_A13_T2.js",{"sha256":"c9b1d7d8136f7e47b68e9e9aba5b2f38c9b852613a5e35254c4aa713d29eb832","kind":"finally","calls":8}],
  ["test/language/statements/try/S12.14_A13_T3.js",{"sha256":"2e860269be88043d486e8d4819bb41f6cfeea0e5bfbb287467b74cd00fe9e5ab","kind":"both","calls":7}],
]);

const reference=Symbol("reference");
const scenarios={
  catch:[1,2,1,"ex2"],
  finally:[1,"exc",reference,"exc",reference,"ex2",2,2],
  both:[1,0,1,"ex2","ex2","ex3",2],
};

function pattern(kind) {
  const out=scenarios[kind];
  const values=new Map(), events=[];
  const set=(key,value) => { events.push(["set",key,value]); values.set(key,value); };
  const get=key => { assert.ok(values.has(key),key); events.push(["get",key,values.get(key)]); };
  for (const [id,answer] of out.entries()) {
    const n=id+1,x="x"+n,c="c"+n,normal=typeof answer==="number";
    const counted=kind!=="catch",early=kind==="both" && (n===2 || n===3);
    values.set(x,undefined);
    if (counted) { set(c,0);set(c,1); }
    if (normal) set(x,answer);
    if (early) get(c);
    if (normal && n!==8) get(x);
    if (counted && !early) get(c);
  }
  return {values,events};
}

function probeCalls(row,mode,spec,source) {
  instrument(row,mode,spec,source,other => {
    const {path}=row, {values,events}=pattern(spec.kind);
    const complete=counters(other,path,values.keys(),events);
    return result => {
      assert.equal(result,undefined,path);
      complete();
    };
  });
  // A separate function invocation distinguishes a missing-variable error from text.
  instrument(row,mode,spec,source,other => {
    const {path}=row;
    const ref=new Script("ReferenceError").runInContext(other,{timeout:1000});
    return result => {
      assert.equal(result,undefined,path);
      for (const [id,expected] of scenarios[spec.kind].entries()) {
        const n=id+1,c="c"+n;
        if (spec.kind!=="catch") other[c]=0;
        const call=()=>new Script("myFunction"+n+"()").runInContext(other,{timeout:1000});
        if (typeof expected==="number") assert.equal(call(),expected,path);
        else {
          let threw=false;
          try { call(); } catch(error) {
            threw=true;
            if (expected===reference) assert.equal(error.constructor,ref,path);
            else assert.equal(error,expected,path);
          }
          assert.ok(threw,path);
        }
        if (spec.kind!=="catch") assert.equal(other[c],1,path);
      }
    };
  });
}

export const observer=makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path}=row;
  const names=["e","err","ex1","someValue"];
  for (let n=1;n<=8;n++) names.push("x"+n,"c"+n,"myFunction"+n);
  for (const name of names) assert.equal(name in ctx,false,path);
  assert.equal(scenarios[spec.kind].length,spec.calls,path);
  const passed=noFailure(ctx,path);
  return value => {
    assert.equal(value,undefined,path);
    passed();
    const {values}=pattern(spec.kind),seen=new Set();
    for (let n=1;n<=spec.calls;n++) {
      const name="myFunction"+n,fn=ctx[name];
      assert.equal(typeof fn,"function",path);
      assert.equal(fn.name,name,path);
      assert.equal(fn.length,0,path);
      values.set(name,fn);
      seen.add(fn);
    }
    assert.equal(seen.size,spec.calls,path);
    bindings(ctx,path,names,values);
    probeCalls(row,mode,spec,source);
  };
});
