import assert from "node:assert/strict";
import { makeObserver } from "./try-flow.mjs";
import { shell } from "./sm-typed-shell.mjs";
import { trapLength } from "./sm-typed-includes.mjs";

const cases = new Map([
  ["test/staging/sm/TypedArray/find-and-findIndex.js",{"sha256":"80c4765472b004af83881b5d78b05b45eb4bf17a7b8640aaaf8860f714ce3cd1","kind":"find","probes":579,"profile":"smTypedFind"}],
  ["test/staging/sm/TypedArray/findLast-and-findLastIndex.js",{"sha256":"5cd2ac67d791b41fb96f1dd7b5626bcd14231ef29b741cd4839d1b1fd45f3b81","kind":"findLast","probes":579,"profile":"smTypedFind"}],
]);

const basic = [0,1,2,3,4,5];
const float = [-0,0,1,5,NaN,6];

export const smTypedFind = makeObserver(cases,(ctx,{path},mode,spec) => {
  const { all, prototype } = shell(ctx,path);
  const names = [spec.kind,spec.kind+"Index"];
  const reverse = spec.kind==="findLast";
  const getLength = Object.getOwnPropertyDescriptor(prototype,"length").get;
  const getBuffer = Object.getOwnPropertyDescriptor(prototype,"buffer").get;
  const hostile = trapLength(ctx,path);
  const views = new Set(), buffers = new Set(), errors = new Set();
  const floatIds = [7,8,9,17,18,19];
  let block=0, step=0, assertions=0, results=0, reads=0, filters=0, seenLists=0;
  let receiver, prepared, selection, list, expected, waiting, thrown;
  const special = () => block>=40;
  const ctorIndex = () => special() ? floatIds[block-40] : Math.floor(block/2);
  function capture(v) {
    const i=ctorIndex(), xs=special()?float:basic;
    assert.equal(Object.getPrototypeOf(v),all[i].prototype,path);
    assert.equal(Reflect.apply(getLength,v,[]),xs.length,path);
    const b=Reflect.apply(getBuffer,v,[]);
    const shared=i>=10;
    assert.equal(Object.getPrototypeOf(b),shared?ctx.SharedArrayBuffer.prototype:ctx.ArrayBuffer.prototype,path);
    if (shared) assert.equal(b,prepared,path);
    else assert.equal(prepared,undefined,path);
    assert.equal(b.byteLength,xs.length*all[i].BYTES_PER_ELEMENT,path);
    assert.ok(!views.has(v) && !buffers.has(b),path);
    prepared=undefined;
    views.add(v); buffers.add(b);
    if (special()) assert.equal(Object.hasOwn(v,"length"),false,path);
    else hostile.check(v);
    for(let j=0;j<xs.length;j++) assert.equal(v[j],xs[j],path);
    receiver=v;
  }

  // Observe every call to the actual shell predicate and the array
  // returned by Array.prototype.filter before the second pass.
  const arrays=ctx.Array.prototype;
  const predicate=ctx.isFloatConstructor;
  arrays.filter=new Proxy(arrays.filter,{apply(fn,self,args) {
    if (self!==all) return Reflect.apply(fn,self,args);
    assert.equal(block,40,path);
    assert.equal(filters,0,path);
    assert.equal(args.length,1,path);
    assert.equal(args[0],predicate,path);
    const cb=new Proxy(args[0],{apply(f,r,xs) {
      assert.equal(r,undefined,path);
      assert.equal(xs.length,3,path);
      assert.equal(xs[0],all[filters],path);
      assert.equal(xs[1],filters,path);
      assert.equal(xs[2],all,path);
      const answer=Reflect.apply(f,r,xs);
      assert.equal(answer,floatIds.includes(filters),path);
      filters++;
      return answer;
    }});
    selection=Reflect.apply(fn,self,[cb]);
    assert.equal(filters,20,path);
    assert.equal(Object.getPrototypeOf(selection),arrays,path);
    assert.equal(selection.length,6,path);
    for(let i=0;i<6;i++) assert.equal(selection[i],all[floatIds[i]],path);
    return selection;
  }});
  let outer=0, inner=0, selected=0, methods;
  arrays.forEach=new Proxy(arrays.forEach,{apply(fn,self,args) {
    if (self===all) {
      assert.equal(block,0,path);
      outer++;
    } else if (self===selection && selection) {
      assert.equal(block,40,path);
      selected++;
    } else if (!special() && step===0 && self?.length===2 && self[0]===names[0]) {
      if (!methods) methods=self;
      assert.equal(methods,self,path);
      assert.equal(self[1],names[1],path);
      assert.equal(block,inner*2,path);
      inner++;
    } else if (!special() && step===3 && self?.length===8 && self[0]===undefined) {
      assert.equal(list,undefined,path);
      list=self;
      for(let i=0;i<5;i++) assert.equal(self[i],[undefined,null,true,1,"foo"][i],path);
      assert.equal(Object.getPrototypeOf(self[5]),arrays,path);
      assert.equal(self[5].length,0,path);
      assert.equal(Object.getPrototypeOf(self[6]),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(self[6]),[],path);
      assert.equal(typeof self[7],"symbol",path);
      seenLists++;
    }
    return Reflect.apply(fn,self,args);
  }});

  for(const [index,tag] of names.entries()) {
    const method=prototype[tag];
    assert.equal(method.name,tag,path);
    assert.equal(method.length,1,path);
    prototype[tag]=new Proxy(method,{apply(fn,self,args) {
      assert.equal(index,(special()?step:block)%2,path);
      assert.equal(expected,undefined,path);
      if (waiting) {
        assert.equal(self,waiting.receiver,path);
        assert.equal(thrown,undefined,path);
        if (step<11) {
          assert.equal(args.length,1,path);
          assert.equal(typeof args[0],"function",path);
          assert.equal(args[0].length,0,path);
          args[0]=new Proxy(args[0],{apply(){ assert.fail(path); }});
        } else if (step===11) assert.equal(args.length,0,path);
        else {
          assert.equal(args.length,1,path);
          assert.equal(args[0],1,path);
        }
        try { return Reflect.apply(fn,self,args); }
        catch(e) {
          assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path);
          assert.ok(!errors.has(e),path);
          errors.add(e);
          thrown=e;
          throw e;
        }
      }
      assert.ok(special() ? step<6 && selection : step===1 || step===2,path);
      assert.equal(args.length,1,path);
      assert.equal(typeof args[0],"function",path);
      assert.equal(args[0].length,1,path);
      if (receiver===undefined) capture(self);
      assert.equal(receiver,self,path);
      const xs=special()?float:basic;
      const match=special()?[4,1,0][Math.floor(step/2)]:step===1?3:-1;
      let pos=0;
      const callback=new Proxy(args[0],{apply(f,that,params) {
        const k=reverse?xs.length-1-pos:pos;
        assert.equal(that,undefined,path);
        assert.equal(params.length,3,path);
        assert.equal(params[0],xs[k],path);
        assert.equal(params[1],k,path);
        assert.equal(params[2],self,path);
        const found=Reflect.apply(f,that,params);
        assert.equal(found,k===match,path);
        pos++;
        reads++;
        return found;
      }});
      const actual=Reflect.apply(fn,self,[callback]);
      assert.equal(pos,match<0?xs.length:reverse?xs.length-match:match+1,path);
      assert.equal(actual,index===1?match:match<0?undefined:xs[match],path);
      expected={actual};
      results++;
      return actual;
    }});
  }

  function next() {
    step++;
    if(step!==(special()?6:13)) return;
    if (!special()) hostile.check(receiver);
    list=receiver=undefined;
    step=0;
    block++;
  }
  ctx.assert.sameValue=new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],args[1],path);
    const shared=typeof args[0]==="object" && args[0]!==null &&
      Object.getPrototypeOf(args[0])===ctx.SharedArrayBuffer.prototype;
    if (shared) {
      assert.ok(ctorIndex()>=10,path);
      assert.equal(step,0,path);
      assert.equal(prepared,undefined,path);
      prepared=args[0];
    } else if (!special() && step===0) {
      assert.equal(args[0],1,path);
    } else {
      assert.ok(expected,path);
      assert.equal(args[0],expected.actual,path);
      expected=undefined;
    }
    const result=Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    if(!shared) next();
    assertions++;
    return result;
  }});
  ctx.assert.throws=new Proxy(ctx.assert.throws,{apply(fn,self,args) {
    assert.ok(!special() && step>=3 && step<13,path);
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],ctx.TypeError,path);
    assert.equal(typeof args[1],"function",path);
    waiting={receiver:step<11?list[step-3]:receiver};
    const out=Reflect.apply(fn,self,args);
    assert.equal(out,undefined,path);
    assert.ok(thrown,path);
    waiting=thrown=undefined;
    assertions++;
    next();
    return out;
  }});
  return out=>{
    assert.equal(out,undefined,path);
    assert.equal(block,46,path);
    assert.equal(step,0,path);
    assert.equal(outer,1,path);
    assert.equal(inner,20,path);
    assert.equal(seenLists,40,path);
    assert.equal(filters,20,path);
    assert.equal(selected,1,path);
    assert.equal(views.size,46,path);
    assert.equal(buffers.size,46,path);
    assert.equal(errors.size,400,path);
    assert.equal(results,116,path);
    assert.equal(reads,reverse?516:496,path);
    assert.equal(prepared,undefined,path);
    assert.equal(assertions,spec.probes,path);
    hostile.finish(40);
  };
});
