import assert from "node:assert/strict";
import { Script } from "node:vm";
import { pinned, select } from "./function-checked.mjs";
import { makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/this/11.1.1-1.js",{"sha256":"bab90f9c1a4d2e31e6789fe8f994b5a573391c05485c6d3290a97445ca40be1b","kind":"top","probes":1,"profile":"scriptReceiver","dynamic":false}],
  ["test/language/expressions/this/S11.1.1_A3.1.js",{"sha256":"be99004f8e76e7d01c3dfa23584281888a89bd70a096d1604014bb01fb35c06e","kind":"called","probes":2,"profile":"scriptReceiverSloppy","dynamic":true}],
  ["test/language/expressions/this/S11.1.1_A3.2.js",{"sha256":"ee5c2a722df3a8dd729666593ea36dfa1ad3f02bfff84b17d4c1f0085ba2d7c6","kind":"built","probes":2,"profile":"scriptReceiverDynamic","dynamic":true}],
  ["test/language/expressions/this/S11.1.1_A4.1.js",{"sha256":"e96479cd7eb9b7d343c6d9cd4a5955a5756216014946ad0568bc8dfa5de78135","kind":"compiled","probes":2,"profile":"scriptReceiverDynamic","dynamic":true}],
  ["test/language/expressions/this/S11.1.1_A4.2.js",{"sha256":"5a2cd6d8326e6abd9143f3128ab745e05a51fa25f71d225a4e24efff3738e9f6","kind":"created","probes":2,"profile":"scriptReceiverDynamic","dynamic":true}],
]);


const profiles = new Map([
  ["scriptReceiver",{flags:[],modes:["sloppy","strict"]}],
  ["scriptReceiverSloppy",{flags:["noStrict"],modes:["sloppy"]}],
  ["scriptReceiverDynamic",{flags:[],modes:["sloppy","strict"]}]
]);
const {permitsEval,verifyEval,requireSource,trace}=pinned(cases,profiles);
export {permitsEval,verifyEval};

const descriptor = Object.getOwnPropertyDescriptor;
const prototype = Object.getPrototypeOf;
function data(target,k,v,configurable,path) {
  const d=descriptor(target,k);
  assert.equal(d.value,v,path);
  assert.deepEqual([d.writable,d.enumerable,d.configurable],[true,true,configurable],path);
}
function closure(ctx,f,name,path) {
  assert.equal(typeof f,"function",path);
  assert.equal(f.name,name,path);
  assert.equal(f.length,0,path);
  assert.equal(prototype(f),ctx.Function.prototype,path);
  assert.equal(prototype(f.prototype),ctx.Object.prototype,path);
  assert.equal(f.prototype.constructor,f,path);
}
function self(v,f,path) {
  assert.equal(prototype(v),f.prototype,path);
  assert.deepEqual(Reflect.ownKeys(v),["THIS"],path);
  data(v,"THIS",v,true,path);
}

function observeExtra(ctx,path,kind) {
  const compiled=kind==="compiled" || kind==="created";
  const constructing=kind==="built" || kind==="created";
  const outer=ctx.globalThis;
  const intrinsic=ctx.Function;
  const proto=ctx.Object.prototype;
  const saved=proto.toString;
  const funcs=[], observed=[], strings=[], receivers=[];
  let wrapper;
  if (compiled) {
    const first=constructing?"this.THIS = this":"return this";
    const second=constructing?"this.THIS = eval('this')":"return eval('this')";
    const expected=[first,second];
    wrapper=new Proxy(intrinsic,{
      construct(target,args,publicTarget) {
        assert.equal(publicTarget,wrapper,path);
        assert.equal(args.length,1,path);
        const i=funcs.length;
        assert.equal(i,observed.length,path);
        assert.ok(i<expected.length,path);
        assert.equal(args[0],expected[i],path);
        const f=Reflect.construct(target,args,target);
        closure(ctx,f,"anonymous",path);
        funcs.push(f);
        const fn=new Proxy(f,{
          apply(callee,base,list) {
            assert.equal(constructing,false,path);
            assert.equal(i,observed.length,path);
            assert.equal(list.length,0,path);
            assert.equal(base,undefined,path);
            const result=Reflect.apply(callee,base,list);
            assert.equal(result,outer,path);
            observed.push(result);
            return result;
          },
          construct(callee,list,newTarget) {
            assert.equal(constructing,true,path);
            assert.equal(i,observed.length,path);
            assert.equal(newTarget,fn,path);
            assert.equal(list.length,0,path);
            const obj=Reflect.construct(callee,list,callee);
            self(obj,callee,path);
            observed.push(obj);
            return obj;
          }
        });
        return fn;
      }
    });
    ctx.Function=wrapper;
  }
  if (constructing) {
    proto.toString=new Proxy(saved,{
      apply(method,base,args) {
        const i=receivers.length;
        assert.ok(i<2,path);
        assert.equal(args.length,0,path);
        const f=compiled?funcs[i]:ctx[i===0?"SetThis":"SetEvalThis"];
        self(base,f,path);
        if (compiled) {
          assert.equal(base,observed[i],path);
          assert.equal(ctx.MyObject,base,path);
        }
        const result=Reflect.apply(method,base,args);
        assert.equal(result,"[object Object]",path);
        receivers.push(base);
        strings.push(result);
        return result;
      }
    });
  }
  return output=>{
    if (constructing) proto.toString=saved;
    if (compiled) ctx.Function=intrinsic;
    assert.equal(output,undefined,path);
    if (compiled) {
      assert.equal(funcs.length,2,path);
      assert.notEqual(funcs[0],funcs[1],path);
      assert.equal(observed.length,2,path);
    }
    if (constructing) {
      assert.equal(receivers.length,2,path);
      assert.equal(strings.length,2,path);
      assert.notEqual(receivers[0],receivers[1],path);
      assert.notEqual(prototype(receivers[0]),prototype(receivers[1]),path);
      self(receivers[0],compiled?funcs[0]:ctx.SetThis,path);
    }
    if (kind==="called") {
      const pair=new Script("[ReturnThis(),ReturnEvalThis()]").runInContext(ctx,{timeout:1000});
      assert.equal(pair.length,2,path);
      assert.equal(pair[0],outer,path);
      assert.equal(pair[1],outer,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path}=row;
  const kind=spec.kind;
  const initialEval=ctx.eval;
  const initialFunction=ctx.Function;
  const clean=noFailure(ctx,path);
  if (kind==="top") {
    assert.equal(permitsEval(row,spec.profile),false,path);
    let calls=0;
    ctx.assert.notSameValue=new Proxy(ctx.assert.notSameValue,{
      apply(fn,base,args) {
        assert.equal(++calls,1,path);
        assert.equal(args.length,2,path);
        assert.equal(args[0],ctx.globalThis,path);
        assert.equal(args[1],undefined,path);
        return Reflect.apply(fn,base,args);
      }
    });
    return result=>{
      clean();
      assert.equal(result,undefined,path);
      assert.equal(calls,1,path);
    };
  }
  requireSource(row,spec,source);
  assert.equal(permitsEval(row,spec.profile),true,path);
  const names=kind==="built"?["SetThis","SetEvalThis"]:kind==="called"?["ReturnThis","ReturnEvalThis"]:["MyFunction"];
  for (const n of [...names,"MyObject","THIS"]) assert.equal(n in ctx,false,path);
  return result=>{
    clean();
    assert.equal(result,undefined,path);
    assert.equal(ctx.Function,initialFunction,path);
    assert.equal(ctx.eval,initialEval,path);
    assert.equal("THIS" in ctx,false,path);
    for (const n of names) {
      const f=ctx[n];
      data(ctx,n,f,false,path);
      closure(ctx,f,n==="MyFunction"?"anonymous":n,path);
    }
    if (kind==="created") {
      data(ctx,"MyObject",ctx.MyObject,false,path);
      self(ctx.MyObject,ctx.MyFunction,path);
    } else assert.equal("MyObject" in ctx,false,path);
    trace(row,mode,spec,source,other=>observeExtra(other,path,kind));
  };
}

export const scriptReceiver=makeObserver(select(cases,"scriptReceiver"),monitor);
export const scriptReceiverSloppy=makeObserver(select(cases,"scriptReceiverSloppy"),monitor);
export const scriptReceiverDynamic=makeObserver(select(cases,"scriptReceiverDynamic"),monitor);
