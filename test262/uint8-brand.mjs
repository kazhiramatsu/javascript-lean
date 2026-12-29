import assert from "node:assert/strict";
import { factoryRoster } from "./typed-callback.mjs";
import { makeObserver } from "./try-flow.mjs";
import { pinned, scripts } from "./function-checked.mjs";

const cases = new Map([
  ["test/built-ins/Uint8Array/prototype/toBase64/receiver-not-uint8array.js",{"sha256":"8f2d917c6f861bb02dd53c9c30cd0ed2cbf591725ec150a442033658aeccdff8","kind":"toBase64","probes":11,"profile":"uint8Brand"}],
  ["test/built-ins/Uint8Array/prototype/toHex/receiver-not-uint8array.js",{"sha256":"6b5f5fe4aa479c477c3a63cfdcb746f79945ec87fc97586d0a21105f09de114c","kind":"toHex","probes":74,"profile":"uint8Brand"}],
]);

const profile = "uint8Brand";
const helpers = new Map(scripts);
helpers.set("testTypedArray.js","5123918585ff2c0865126a811d92952fcf75c352fb9f94de2d16477f95c2b0d0");
const gate = pinned(cases,new Map([[profile,{
  includes:["testTypedArray.js"],modes:["sloppy","strict"],flags:[]
}]]),helpers);
export const { verifyEval, permitsEval } = gate;

function capture(ctx,path,{kind,probes},extra) {
  const direct = kind === "toBase64";
  factoryRoster(ctx,false,direct);
  const constructors = [...ctx.typedArrayConstructors];
  const modes = direct ? [ctx.makePassthrough] : [...ctx.typedArrayCtorArgFactories];
  assert.equal(constructors.length,10,path);
  assert.equal(modes.length,direct ? 1 : 8,path);
  const steps = modes.flatMap(mode=>constructors.map(C=>({C,name:"bound "+mode.name})));
  const holder = ctx.Uint8Array.prototype;
  const seen = new Set();
  let visits=0, probesSeen=0, called=0, errors=0, trap=0, defined=0, batches=0;
  let current=null, argCalls=0, testing=false, raised;
  function watch(object,key,apply) {
    const old=Object.getOwnPropertyDescriptor(object,key);
    Object.defineProperty(object,key,{...old,value:new Proxy(old.value,{apply})});
  }
  function selection(args) {
    assert.equal(args.at(-2),null,path);
    assert.deepEqual([...args.at(-1)],["passthrough"],path);
  }
  function typeError(e) {
    assert.equal(e.constructor,ctx.TypeError,path);
    assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
  }
  watch(ctx.assert,"throws",(fn,self,args)=>{
    const tail=probesSeen>=probes-2;
    assert.equal(args.length,direct&&tail ? 4 : 2,path);
    assert.equal(args[0],ctx.TypeError,path);
    if (direct&&tail) selection(args);
    assert.ok(probesSeen<probes,path);
    ++probesSeen;
    let runs=0, rejected=0;
    args[1]=new Proxy(args[1],{apply(body,receiver,params) {
      assert.equal(++runs,1,path);
      assert.equal(testing,false,path);
      testing=true;
      raised=undefined;
      try { return Reflect.apply(body,receiver,params); }
      catch(e) {
        typeError(e);
        if (extra) assert.equal(e,raised,path);
        rejected++;
        throw e;
      } finally { testing=false; }
    }});
    const output=Reflect.apply(fn,self,args);
    assert.equal(rejected,1,path);
    return output;
  });
  if (extra) {
    if (direct) watch(ctx.Object,"defineProperty",(fn,self,args)=>{
      assert.equal(++defined,1,path);
      assert.equal(args[0],ctx.options,path);
      assert.equal(args[1],"alphabet",path);
      assert.equal(typeof args[2].get,"function",path);
      args[2].get=new Proxy(args[2].get,{apply(getter,receiver,params) {
        trap++;
        return Reflect.apply(getter,receiver,params);
      }});
      return Reflect.apply(fn,self,args);
    });
    watch(ctx,"testWithTypedArrayConstructors",(helper,self,args)=>{
      assert.equal(++batches,1,path);
      assert.equal(args.length,direct ? 3 : 1,path);
      if (direct) selection(args);
      args[0]=new Proxy(args[0],{apply(callback,that,params) {
        const {C,name}=steps[visits++];
        assert.equal(params.length,2,path);
        assert.equal(params[0],C,path);
        assert.equal(params[1].name,name,path);
        current=C;
        argCalls=0;
        const before=probesSeen;
        params[1]=new Proxy(params[1],{apply(make,bound,argv) {
          assert.equal(++argCalls,1,path);
          assert.deepEqual([...argv],[2],path);
          return Reflect.apply(make,bound,argv);
        }});
        const value=Reflect.apply(callback,that,params);
        assert.equal(value,undefined,path);
        const expected=C===ctx.Uint8Array ? 0 : 1;
        assert.equal(argCalls,expected,path);
        assert.equal(probesSeen,before+expected,path);
        current=null;
        return value;
      }});
      return Reflect.apply(helper,self,args);
    });
    watch(holder,kind,(native,receiver,args)=>{
      assert.ok(testing,path);
      assert.equal(++called,probesSeen,path);
      assert.equal(args.length,direct ? 1 : 0,path);
      if (direct) assert.equal(args[0],ctx.options,path);
      if (current) {
        assert.notEqual(current,ctx.Uint8Array,path);
        assert.equal(argCalls,1,path);
        assert.equal(Object.getPrototypeOf(receiver),current.prototype,path);
        assert.equal(receiver.length,2,path);
        assert.ok(!seen.has(receiver),path);
        seen.add(receiver);
      } else if (called===probes-1) {
        assert.ok(Array.isArray(receiver),path);
        assert.equal(receiver.length,0,path);
      } else {
        assert.equal(called,probes,path);
        assert.equal(receiver,undefined,path);
      }
      try { return Reflect.apply(native,receiver,args); }
      catch(e) {
        typeError(e);
        errors++;
        raised=e;
        throw e;
      }
    });
  }
  return result=>{
    assert.equal(result,undefined,path);
    assert.equal(ctx[kind],holder[kind],path);
    assert.equal(probesSeen,probes,path);
    if (extra) {
      assert.equal(visits,steps.length,path);
      assert.equal(seen.size,probes-2,path);
      assert.equal(errors,probes,path);
      assert.equal(defined,direct ? 1 : 0,path);
      assert.equal(trap,0,path);
      assert.equal(batches,1,path);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  gate.requireSource(row,spec,source);
  const finish=capture(ctx,row.path,spec,false);
  return result=>{
    finish(result);
    gate.trace(row,mode,spec,source,other=>capture(other,row.path,spec,true));
  };
}
export const uint8Brand = makeObserver(cases,monitor);
