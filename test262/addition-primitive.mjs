import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, instrument } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/addition/coerce-symbol-to-prim-err.js",{"sha256":"ada7b7d280bc252fd3054bea05b42b3c3dddb8b9a41a2c0335a1c43fcf68f992","kind":"method","probes":4,"profile":"additionPrimitive"}],
  ["test/language/expressions/addition/coerce-symbol-to-prim-invocation.js",{"sha256":"b8ef415aca21861607c2c5c6f9e0f6640039d39da60f920ed99b8d96bba787c0","kind":"inspect","probes":7,"profile":"additionPrimitive"}],
  ["test/language/expressions/addition/coerce-symbol-to-prim-return-obj.js",{"sha256":"e3e2474b99ed5d5274bf7a96e9d22ee0f0119dfec193986e06f081540f6feaa8","kind":"object","probes":4,"profile":"additionPrimitive"}],
  ["test/language/expressions/addition/coerce-symbol-to-prim-return-prim.js",{"sha256":"c5180a8632e1252d0cb09cf5153ca04da8460a2f23d9c209d9caf2a6e91b0493","kind":"primitive","probes":12,"profile":"additionPrimitive"}],
  ["test/language/expressions/addition/get-symbol-to-prim-err.js",{"sha256":"e3aa76e86b42c977e7ce14c9bfca8856a913fe7f8aecd9f58f6e1c9a63486bec","kind":"getter","probes":4,"profile":"additionPrimitive"}],
]);

function captureArgs(path,ctx,x) {
  assert.equal(Reflect.apply(ctx.Object.prototype.toString,x,[]),"[object Arguments]",path);
  expectData(path,x,"length",1,true,false,true);
  expectData(path,x,"0","default",true,true,true);
  assert.ok(!Object.hasOwn(x,"1"),path);
}

function ordinary(path,ctx,owner,accessor) {
  assert.equal(Object.getPrototypeOf(owner),ctx.Object.prototype,path);
  const symbol = ctx.Symbol.toPrimitive;
  assert.deepEqual(Reflect.ownKeys(owner),[symbol],path);
  const d = Object.getOwnPropertyDescriptor(owner,symbol);
  assert.equal(d.configurable,!accessor,path);
  assert.equal(d.enumerable,!accessor,path);
  if (accessor) {
    assert.equal(typeof d.get,"function",path);
    assert.equal(d.set,undefined,path);
  } else {
    assert.equal(typeof d.value,"function",path);
    assert.equal(d.writable,true,path);
  }
}

function methodTrace(ctx,path,method) {
  const symbol = ctx.Symbol.toPrimitive;
  const original = ctx.Object.defineProperty;
  const events = [], functions = new Set();
  const saved = [];
  let installed = 0, marker;
  function watch(f,owner,site) {
    return new Proxy(f,{
      apply(target,self,args) {
        assert.equal(self,owner,path);
        const tag = owner === ctx.thrower ? "T" : "C";
        assert.equal(args.length,site === "get" ? 0 : 1,path);
        if (site === "call") assert.equal(args[0],"default",path);
        events.push(site+tag);
        let result;
        try { result = Reflect.apply(target,self,args); }
        catch (e) {
          assert.equal(owner,ctx.thrower,path);
          assert.equal(site,method ? "call" : "get",path);
          marker=e;
          throw e;
        }
        if (method && site === "get") {
          assert.equal(typeof result,"function",path);
          assert.ok(!functions.has(result),path);
          functions.add(result);
          return watch(result,owner,"call");
        }
        assert.equal(owner,ctx.counter,path);
        assert.equal(result,undefined,path);
        return result;
      }
    });
  }
  ctx.Object.defineProperty = new Proxy(original,{
    apply(f,self,args) {
      const [o,k,d] = args;
      assert.equal(args.length,3,path);
      assert.equal(k,symbol,path);
      assert.equal(o,installed++ === 0 ? ctx.thrower : ctx.counter,path);
      assert.deepEqual(Reflect.ownKeys(d),["get"],path);
      return Reflect.apply(f,self,[o,k,{get:watch(d.get,o,"get")}]);
    }
  });
  const root = ctx.Object.prototype;
  for (const key of ["valueOf","toString"]) {
    const d = Object.getOwnPropertyDescriptor(root,key);
    saved.push([key,d]);
    const proxy = new Proxy(d.value,{
      apply(f,self,args) {
        if (self !== ctx.counter) return Reflect.apply(f,self,args);
        events.push(key);
        assert.equal(args.length,0,path);
        const value = Reflect.apply(f,self,args);
        assert.equal(value,key === "valueOf" ? ctx.counter : "[object Object]",path);
        return value;
      }
    });
    Object.defineProperty(root,key,{...d,value:proxy});
  }
  return {
    caught(e) {
      assert.equal(e,marker,path);
      marker=undefined;
    },
    done() {
      try {
        assert.equal(installed,2,path);
        assert.equal(functions.size,method ? 3 : 0,path);
        assert.deepEqual(events,method ?
          ["getT","callT","getC","callC","getT","callT"] :
          ["getT","getC","valueOf","toString","getT"],path);
      } finally {
        ctx.Object.defineProperty = original;
        for (const [name,d] of saved) Object.defineProperty(root,name,d);
      }
    }
  };
}

function payloadTrace(ctx,path,primitive) {
  const symbol = ctx.Symbol.toPrimitive;
  const returned = [], values = [];
  let target, saved, payload;
  Object.defineProperty(ctx,"retVal",{
    configurable:true,enumerable:true,
    get() { return payload; },
    set(x) { values.push(x); payload=x; }
  });
  Object.defineProperty(ctx,"y",{
    configurable:true,enumerable:true,
    set(y) { assert.equal(target,undefined,path); target=y; },
    get() {
      if (target && !saved && Object.hasOwn(target,symbol)) {
        saved=Object.getOwnPropertyDescriptor(target,symbol);
        const proxy = new Proxy(saved.value,{
          apply(fn,self,args) {
            assert.equal(self,target,path);
            assert.equal(args.length,1,path);
            assert.equal(args[0],"default",path);
            const result = Reflect.apply(fn,self,args);
            assert.equal(result,payload,path);
            returned.push(result);
            return result;
          }
        });
        Object.defineProperty(target,symbol,{...saved,value:proxy});
      }
      return target;
    }
  });
  return {
    caught(e) { assert.equal(Object.getPrototypeOf(e),ctx.TypeError.prototype,path); },
    done() {
      assert.ok(saved,path);
      try {
        if (primitive) assert.deepEqual(values,[86,"str",symbol],path);
        else {
          assert.equal(values.length,2,path);
          assert.notEqual(values[0],values[1],path);
          assert.equal(Object.getPrototypeOf(values[0]),ctx.Object.prototype,path);
          assert.deepEqual(Reflect.ownKeys(values[0]),[],path);
          assert.equal(Reflect.apply(ctx.Object.prototype.toString,values[1],[]),"[object Arguments]",path);
          assert.equal(values[1].length,0,path);
        }
        const repetitions = primitive ? 4 : 2;
        assert.equal(returned.length,values.length*repetitions,path);
        for (let i=0;i<returned.length;i++) {
          assert.equal(returned[i],values[Math.floor(i/repetitions)],path);
        }
      } finally { Object.defineProperty(target,symbol,saved); }
    }
  };
}

function trace(ctx,{kind},path) {
  const [checks,TestError] = new Script("[assert,Test262Error]").runInContext(ctx,{timeout:1000});
  const getter = kind === "method" || kind === "getter";
  const effects = getter ? methodTrace(ctx,path,kind === "method") :
    payloadTrace(ctx,path,kind === "primitive");
  const errors = new Set();
  checks.throws = (ctor,callback) => {
    assert.equal(ctor,getter ? TestError : ctx.TypeError,path);
    let error;
    try { Reflect.apply(callback,undefined,[]); } catch (e) { error=e; }
    assert.notEqual(error,undefined,path);
    assert.equal(Object.getPrototypeOf(error),ctor.prototype,path);
    assert.ok(!errors.has(error),path);
    errors.add(error);
    effects.caught(error);
  };
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(errors.size,getter ? 2 : 4,path);
    effects.done();
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path}=row;
  const {kind}=spec;
  const getter = kind === "method" || kind === "getter";
  const expectedError = getter ? ctx.Test262Error : ctx.TypeError;
  const seen = [], errors = new Set();
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,self,args) {
      assert.equal(args.length,kind === "inspect" ? 3 : 2,path);
      assert.equal(args[0],args[1],path);
      seen.push(args[0]);
      return Reflect.apply(fn,self,args);
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args.length,3,path);
      assert.equal(args[0],expectedError,path);
      assert.equal(typeof args[2],"string",path);
      const listener = new Proxy(args[1],{
        apply(body,base,xs) {
          try { return Reflect.apply(body,base,xs); }
          catch (e) {
            assert.equal(Object.getPrototypeOf(e),expectedError.prototype,path);
            assert.equal(e.constructor,expectedError,path);
            assert.ok(!errors.has(e),path);
            errors.add(e);
            seen.push(expectedError);
            throw e;
          }
        }
      });
      return Reflect.apply(fn,self,[args[0],listener,args[2]]);
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(seen.length,spec.probes,path);
    let expected;
    if (getter) {
      assert.notEqual(ctx.thrower,ctx.counter,path);
      for (const owner of [ctx.thrower,ctx.counter]) ordinary(path,ctx,owner,true);
      if (kind === "getter") {
        expected=[expectedError,0,expectedError,1];
        expectData(path,ctx,"callCount",1,true,true,false);
      } else {
        expected=[expectedError,"accessThrower",expectedError,"accessCountercallCounteraccessThrower"];
        expectData(path,ctx,"log",expected[3],true,true,false);
      }
    } else if (kind === "inspect") {
      assert.notEqual(ctx.left,ctx.right,path);
      for (const name of ["left","right"]) {
        ordinary(path,ctx,ctx[name],false);
        assert.equal(ctx[name+"ThisVal"],ctx[name],path);
        captureArgs(path,ctx,ctx[name+"Args"]);
      }
      assert.notEqual(ctx.leftArgs,ctx.rightArgs,path);
      expected=["leftright",ctx.left,1,"default",ctx.right,1,"default"];
      expectData(path,ctx,"log","leftright",true,true,false);
    } else {
      ordinary(path,ctx,ctx.y,false);
      expected=[expectedError,expectedError,expectedError,expectedError];
      if (kind === "primitive") {
        expected=[87,88,"s86","86s","0str","str0","sstr","strs",...expected];
        assert.equal(ctx.retVal,ctx.Symbol.toPrimitive,path);
      } else {
        assert.equal(Reflect.apply(ctx.Object.prototype.toString,ctx.retVal,[]),"[object Arguments]",path);
      }
    }
    assert.equal(seen.length,expected.length,path);
    for (let i=0;i<seen.length;i++) assert.equal(seen[i],expected[i],path);
    if (kind !== "inspect") instrument(row,mode,spec,source,other=>trace(other,spec,path));
  };
}

export const additionPrimitive = makeObserver(cases,monitor);
