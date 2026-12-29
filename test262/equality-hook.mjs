import assert from "node:assert/strict";
import { Script } from "node:vm";
import { bindings, makeObserver } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/equals/coerce-symbol-to-prim-err.js",{"sha256":"04cab797ed9519cfe509366f39729e0fb28fef2be8a1905b1c54e95fdd902800","profile":"equalityHook","kind":"method","probes":1}],
  ["test/language/expressions/equals/coerce-symbol-to-prim-invocation.js",{"sha256":"3ebb6d86cac3a6dd2a9027421104185c0ceb34677b1219e000a3482ad70b2bcf","profile":"equalityHook","kind":"record","probes":4}],
  ["test/language/expressions/equals/coerce-symbol-to-prim-return-obj.js",{"sha256":"05949abebba18a0df1af12677c5aa4231a1efbb0dda742547d4be7365062c079","profile":"equalityHook","kind":"objects","probes":3}],
  ["test/language/expressions/equals/coerce-symbol-to-prim-return-prim.js",{"sha256":"721b367d7983a5c716d77473324e10bdbc5a644d10d78fb1751f7460f7d31216","profile":"equalityHook","kind":"values","probes":6}],
  ["test/language/expressions/equals/get-symbol-to-prim-err.js",{"sha256":"0c902f0fb0cd373e957e52ae3ee7e055a1d9d0ff246b77f2e76bb8d4d8d856b0","profile":"equalityHook","kind":"getter","probes":1}],
  ["test/language/expressions/equals/to-prim-hint.js",{"sha256":"61e2ce94f83690867f426d2256f714216eedf7955bbb8f5d86f01f1cffba426e","profile":"equalityHook","kind":"hint","probes":6}],
]);

const profiles = new Map([["equalityHook",{flags:[],modes:["sloppy","strict"]}]]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);
const names = ["y","callCount","thisVal","args","retVal","obj","count"];
const hintBindings = new Script("[obj,count]");

function descriptor(target,key,kind,path) {
  const d = Object.getOwnPropertyDescriptor(target,key);
  assert.ok(d,path);
  if (kind === "getter") {
    assert.equal(typeof d.get,"function",path);
    assert.equal(d.set,undefined,path);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,false,path);
  } else {
    assert.equal(typeof d.value,"function",path);
    assert.equal(d.writable,true,path);
    assert.equal(d.enumerable,true,path);
    assert.equal(d.configurable,true,path);
  }
}

function observe(ctx,path,spec,hook) {
  const events = [], key = ctx.Symbol.toPrimitive, proto = ctx.Object.prototype;
  const numValue = ctx.Number.prototype.valueOf, strValue = ctx.String.prototype.valueOf;
  const errorProto = ctx.Test262Error.prototype;
  const wrap = fn => new Proxy(fn,{
    apply(fn,self,args) {
      const e = {self,args:[...args],input:ctx.retVal};
      events.push(e);
      try {
        e.value = Reflect.apply(fn,self,args);
        return e.value;
      } catch (error) {
        e.error = error;
        throw error;
      }
    }
  });
  if (spec.kind === "getter") {
    ctx.Object.defineProperty = new Proxy(ctx.Object.defineProperty,{
      apply(fn,self,args) {
        assert.equal(args.length,3,path);
        assert.equal(args[1],key,path);
        args[2].get = wrap(args[2].get);
        return Reflect.apply(fn,self,args);
      }
    });
  } else {
    let receiver;
    Object.defineProperty(ctx,"y",{
      configurable:true,
      get() { return receiver; },
      set(obj) {
        assert.equal(receiver,undefined,path);
        receiver = obj;
        Object.defineProperty(obj,key,{
          configurable:true,
          set(fn) {
            assert.equal(this,obj,path);
            Object.defineProperty(obj,key,{value:wrap(fn),writable:true,enumerable:true,configurable:true});
          }
        });
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    const count = spec.kind === "objects" ? 3 : spec.kind === "values" ? 6 : 1;
    assert.equal(events.length,count,path);
    const primitives = [86,86,"str","str",key,key], seen = new Set();
    for (const [i,e] of events.entries()) {
      assert.equal(e.self,ctx.y,path);
      assert.equal(e.args.length,spec.kind === "getter" ? 0 : 1,path);
      if (e.args.length) assert.equal(e.args[0],"default",path);
      if (spec.kind === "getter" || spec.kind === "method") {
        assert.equal(Object.getPrototypeOf(e.error),errorProto,path);
        continue;
      }
      assert.equal(Object.hasOwn(e,"error"),false,path);
      if (spec.kind === "objects") {
        assert.equal(e.value,e.input,path);
        assert.equal(seen.has(e.value),false,path);
        seen.add(e.value);
        assert.equal(Object.getPrototypeOf(e.value),[proto,ctx.Number.prototype,ctx.String.prototype][i],path);
        if (i === 1) assert.equal(Reflect.apply(numValue,e.value,[]),+0,path);
        if (i === 2) assert.equal(Reflect.apply(strValue,e.value,[]),"",path);
      } else if (spec.kind === "values") {
        assert.equal(e.input,primitives[i],path);
        assert.equal(e.value,e.input,path);
      } else assert.equal(e.value,undefined,path);
    }
    assert.equal(ctx.Symbol.toPrimitive,hook,path);
  };
}

export const equalityHook = makeObserver(cases,(ctx,row,mode,spec,source) => {
  requireSource(row,spec,source);
  const {path} = row, hook = ctx.Symbol.toPrimitive, proto = ctx.Object.prototype;
  const p = literalProbes(ctx,path), test = ctx.Test262Error, type = ctx.TypeError;
  const stringValue = ctx.String.prototype.valueOf;
  for (const x of names) assert.equal(x in ctx,false,path);
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(ctx.Symbol.toPrimitive,hook,path);
    const globals = new Map();
    let receiver;
    if (spec.kind === "hint") {
      const lexical = hintBindings.runInContext(ctx,{timeout:1000});
      receiver = lexical[0];
      assert.equal(lexical[1],2,path);
      for (const count of [1,2]) {
        p.same("default");
        p.same(true);
        p.same(count);
      }
    } else {
      receiver = ctx.y;
      globals.set("y",receiver);
      if (spec.kind === "objects") {
        for (let i=0;i<3;i++) p.throws(type);
        globals.set("retVal",ctx.retVal);
        assert.equal(Reflect.apply(stringValue,ctx.retVal,[]),"",path);
      } else if (spec.kind === "values") {
        globals.set("retVal",hook);
        p.same(false,"number primitive (not equal)");
        p.same(true,"number primitive (equal)");
        p.same(false,"string primitive (not equal)");
        p.same(true,"sting primitive (equal)");
        p.same(false,"symbol (not equal)");
        p.same(true,"symbol (equal)");
      } else if (spec.kind === "record") {
        globals.set("callCount",1);
        globals.set("thisVal",receiver);
        globals.set("args",ctx.args);
        assert.equal(ctx.args.length,1,path);
        assert.equal(ctx.args[0],"default",path);
        p.same(1,"method invoked exactly once");
        p.same(receiver,"`this` value is the object being compared");
        p.same(1,"method invoked with exactly one argument");
        p.same("default",'method invoked with the string "default" as the first argument');
      } else p.throws(test);
    }
    p.finish(spec.probes);
    bindings(ctx,path,names,globals);
    assert.equal(Object.getPrototypeOf(receiver),proto,path);
    descriptor(receiver,hook,spec.kind,path);
    if (spec.kind !== "hint") trace(row,mode,spec,source,t => observe(t,path,spec,hook));
  };
});
