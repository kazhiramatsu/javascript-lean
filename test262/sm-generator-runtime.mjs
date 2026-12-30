import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned, scripts } from "./function-checked.mjs";
import { makeObserver, bindings } from "./try-flow.mjs";
import { traceSyntaxErrors } from "./sm-eval-syntax.mjs";

const cases = new Map([
  ["test/staging/sm/generators/runtime.js",{"sha256":"792d4fec5ef4d067effedece8ce7917124aac23c360798ef27711d09155f68b8","kind":"runtime","probes":44,"profile":"smGeneratorRuntime","dynamic":true,"errors":2}],
]);


const helpers=new Map(scripts).set("compareArray.js",
  "3330423fe116cd96db70077d194471319ae9767ba1c8e2f73d7c133c5204509d");
const gate=pinned(cases,new Map([["smGeneratorRuntime",{
  flags:[],modes:["sloppy","strict"],includes:["compareArray.js"]
}]]),helpers);
export const permitsEval=(row,profile)=>row.features?.length===0 && gate.permitsEval(row,profile);
export function verifyEval(row,profile,harness) {
  if(profile!=="smGeneratorRuntime") return false;
  assert.deepEqual(row.features,[],row.path);
  return gate.verifyEval(row,profile,harness);
}

export const smGeneratorRuntime=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  gate.requireSource(row,spec,source);
  const {path}=row;
  const {F,G,P,I,display}=new Script(`({
    F:Function, G:Object.getPrototypeOf(function*(){}),
    P:Object.getPrototypeOf((function*(){}).prototype),
    I:Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]())),
    display:Function.prototype.toString
  })`).runInContext(ctx,{timeout:1000});
  const ctor=G.constructor, text=f=>Reflect.apply(display,f,[]);
  const checked=traceSyntaxErrors(ctx,path,[null,null]);
  const seen=[], originals=new Map();
  for(const name of ["sameValue","notSameValue","compareArray","throws"]) {
    const original=ctx.assert[name];
    originals.set(name,original);
    ctx.assert[name]=new Proxy(original,{
      apply(fn,self,args) {
        const result=Reflect.apply(fn,self,args);
        assert.equal(result,undefined,path);
        seen.push([name,...args]);
        return result;
      }
    });
  }
  return result=>{
    for(const [name,fn] of originals) ctx.assert[name]=fn;
    checked();
    assert.equal(result,undefined,path);
    assert.equal(seen.length,spec.probes,path);
    const globals=new Map([
      ["GeneratorFunctionPrototype",G],["GeneratorFunction",ctor],["GeneratorObjectPrototype",P]
    ]);
    bindings(ctx,path,globals.keys(),globals);
    assert.equal(Object.getPrototypeOf(ctx.g),G,path);
    assert.equal(Object.getPrototypeOf(ctx.f),F.prototype,path);
    assert.equal(text(ctx.g),"function* g() { yield 1; }",path);
    const take=(name,arity)=>{
      const [kind,...args]=seen.shift();
      assert.equal(kind,name,path);
      assert.equal(args.length,arity,path);
      return args;
    };
    const same=(value,...label)=>{
      const args=take("sameValue",2+label.length);
      for(const [i,v] of [value,value,...label].entries()) assert.equal(args[i],v,path);
    };
    const pair=values=>{
      for(const names of take("compareArray",2)) {
        assert.equal(Object.getPrototypeOf(names),ctx.Array.prototype,path);
        assert.deepEqual([...names],values,path);
      }
    };
    const syntax=source=>{
      const [error,wrapper]=take("throws",2);
      assert.equal(error,ctx.SyntaxError,path);
      assert.equal(text(wrapper),"function anonymous(\n) {\n"+source+"\n}",path);
    };
    const fields=["length","name","prototype"];
    pair(fields);
    for(const key of fields) {
      same(key!=="prototype",key);
      same(key==="prototype",key);
      same(false,key);
    }
    same(F.prototype);
    const [special,ordinary]=take("notSameValue",2);
    assert.equal(special,G,path); assert.equal(ordinary,F.prototype,path);
    same(F.prototype);
    same(G);
    same(I);
    same(P);
    pair(["constructor","next","return","throw"]);
    pair([Symbol.toStringTag]);
    same(G);
    same(true);
    same(F);
    same(true);
    same(text(ctx.g));
    same(true);
    same(false);
    for(let i=0;i<7;i++) same(true);
    syntax("GeneratorFunction('yield', 'return yield')");
    same(true);
    syntax("GeneratorFunction('\"use strict\"; with (x) return foo;')");
    same("function* anonymous(\n) {\nyield 10\n}");
    const protos=[...take("notSameValue",2),...take("notSameValue",2)];
    assert.equal(new Set(protos).size,4,path);
    assert.equal(protos[3],ctx.g.prototype,path);
    for(const o of protos) {
      assert.equal(Object.getPrototypeOf(o),P,path);
      assert.deepEqual(Reflect.ownKeys(o),[],path);
    }
    same("object");
    same(G,"object");
    same(P);
    same(false);
    same("object");
    pair([]);
    assert.equal(seen.length,0,path);
  };
});
