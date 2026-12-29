import assert from "node:assert/strict";
import { bindings, makeObserver, noFailure } from "./try-flow.mjs";
import { literalProbes } from "./literal-probes.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/language/expressions/does-not-equals/S11.9.2_A7.1.js",{"sha256":"6c9fa2d20d22cca1fa7980fa35391b7193cbd146a3a2e86e6357cfb814d0f834","profile":"equalityIdentity","kind":"looseDifferent","probes":0}],
  ["test/language/expressions/equals/S11.9.1_A7.1.js",{"sha256":"31c1a9b976e9f3614d68081591cd86afe0c405c785255c4c4cc671bbb4c90295","profile":"equalityIdentity","kind":"loose","probes":0}],
  ["test/language/expressions/equals/symbol-abstract-equality-comparison.js",{"sha256":"f9a5fec74b32e5d481c4d97ee99cee10100a9c86cff705bcd8bdd555057612bb","profile":"equalityIdentity","kind":"symLoose","probes":7}],
  ["test/language/expressions/equals/symbol-strict-equality-comparison.js",{"sha256":"381c00bbb540124eb962ced36d23b897eb8443ea0ea34a98de1a39089958002e","profile":"equalityIdentity","kind":"symStrict","probes":7}],
  ["test/language/expressions/strict-does-not-equals/S11.9.5_A7.js",{"sha256":"a9d8887944b1eb4af79e525372d32abb4e63b7d3939bd78c617a81d96ddee439","profile":"equalityIdentity","kind":"strictDifferent","probes":0}],
  ["test/language/expressions/strict-equals/S11.9.4_A7.js",{"sha256":"3ec7a9fdf5b4d1b6e680671ad84f1b774acc87af7eb72d9c00c1e93767746b2a","profile":"equalityIdentity","kind":"strict","probes":0}],
]);

const profiles = new Map([["equalityIdentity",{flags:[],modes:["sloppy","strict"]}]]);
export const { verifyEval, requireSource, trace } = pinned(cases,profiles);

const names = ["x","y","symA","symB"];
const suffix = [["Boolean",true],["Number",1],["Number",1],["String","1"],["String","1"],["Boolean",true]];
const loose = [["Boolean",true],["Boolean",true],["Number",1],["Number",1],["String","x"],["String","x"],["Object"],["Object"]];
const strict = [["Object"],["Object"],["Object",true],["Object",true],["Object",false],["Object",false],["Object",+0],["Object",-0]];

function traceObjects(ctx,path,spec) {
  const initial = spec.kind.startsWith("strict") ? strict : loose;
  const events = [], fail = noFailure(ctx,path);
  const original = {Object:ctx.Object,Boolean:ctx.Boolean,Number:ctx.Number,String:ctx.String};
  const convert = new Map([["boolean",original.Boolean],["string",original.String],["number",original.Number]]);
  const values = new Map([...convert].map(([k,fn]) => [k,fn.prototype.valueOf]));
  for (const [name,ctor] of Object.entries(original)) {
    const proxy = new Proxy(ctor,{
      construct(fn,args,target) {
        assert.equal(target,proxy,path);
        // Keep direct Object construction, including new Object(primitive).
        const result = Reflect.construct(fn,args,fn);
        events.push([name,result,...args]);
        return result;
      }
    });
    ctx[name] = proxy;
  }
  let touched = 0;
  Object.defineProperty(original.Object.prototype,Symbol.toPrimitive,{
    configurable:true,
    get() { touched++; return undefined; }
  });
  const slots = {x:undefined,y:undefined};
  for (const name of ["x","y"]) {
    Object.defineProperty(ctx,name,{
      configurable:true,
      set(value) { slots[name] = value; events.push(["put "+name,value]); },
      get() { events.push(["get "+name,slots[name]]); return slots[name]; }
    });
  }
  return result => {
    fail();
    assert.equal(result,undefined,path);
    assert.equal(touched,0,path);
    const seen = new Set();
    let index = 0;
    function check([ctor,...args]) {
      const [name,obj,...given] = events[index++];
      assert.equal(name,ctor,path);
      assert.equal(given.length,args.length,path);
      assert.equal(seen.has(obj),false,path);
      seen.add(obj);
      if (!args.length) {
        assert.equal(Object.getPrototypeOf(obj),original.Object.prototype,path);
        assert.equal(Reflect.ownKeys(obj).length,0,path);
      } else {
        const type = typeof args[0];
        assert.equal(given[0],args[0],path);
        assert.equal(Object.getPrototypeOf(obj),convert.get(type).prototype,path);
        assert.equal(Reflect.apply(values.get(type),obj,[]),args[0],path);
      }
    }
    initial.forEach(check);
    for (const op of ["put x","get x","put y","get x","get y"]) {
      const [kind,value] = events[index++];
      assert.equal(kind,op,path);
      assert.equal(value,slots.x,path);
    }
    suffix.forEach(check);
    assert.equal(index,events.length,path);
    assert.equal(seen.has(slots.x),false,path);
    assert.equal(slots.x,slots.y,path);
    assert.equal(Object.getPrototypeOf(slots.x),original.Object.prototype,path);
  };
}

function traceSymbols(ctx,path) {
  const original = ctx.Symbol, events = [];
  ctx.Symbol = new Proxy(original,{
    apply(fn,self,args) {
      const symbol = Reflect.apply(fn,self,args);
      events.push(["create",symbol,...args]);
      return symbol;
    }
  });
  original.prototype.valueOf = new Proxy(original.prototype.valueOf,{
    apply(fn,self,args) {
      const result = Reflect.apply(fn,self,args);
      events.push(["valueOf",self,result,...args]);
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    const a = ctx.symA, b = ctx.symB;
    const expected = [["create",a,"66"],["create",b,"66"],["valueOf",a,a],["valueOf",a,a],
      ["valueOf",b,b],["valueOf",b,b]];
    assert.equal(events.length,expected.length,path);
    for (let i=0;i<expected.length;i++) {
      assert.equal(events[i].length,expected[i].length,path);
      for (let k=0;k<expected[i].length;k++) assert.equal(events[i][k],expected[i][k],path);
    }
  };
}

function symbolMessages(p,op) {
  function compare(left,right,answer) {
    p.same(answer,"The result of `"+left+" "+op+" "+right+"` is `"+answer+"`");
  }
  for (const x of ["symA","symB"]) {
    compare(x,x,true);
    compare(x,x+".valueOf()",true);
    compare(x+".valueOf()",x,true);
  }
  compare("symA","symB",false);
}

export const equalityIdentity = makeObserver(cases,(ctx,row,mode,spec,source) => {
  requireSource(row,spec,source);
  const { path } = row, symbols = spec.kind.startsWith("sym");
  const p = literalProbes(ctx,path), fail = noFailure(ctx,path);
  const proto = ctx.Object.prototype;
  const description = Object.getOwnPropertyDescriptor(ctx.Symbol.prototype,"description").get;
  for (const x of names) assert.equal(x in ctx,false,path);
  return result => {
    fail();
    assert.equal(result,undefined,path);
    if (symbols) {
      const a = ctx.symA, b = ctx.symB;
      assert.equal(typeof a,"symbol",path);
      assert.equal(typeof b,"symbol",path);
      assert.notEqual(a,b,path);
      for (const sym of [a,b]) {
        assert.equal(Reflect.apply(description,sym,[]),"66",path);
        assert.equal(Symbol.keyFor(sym),undefined,path);
      }
      bindings(ctx,path,names,new Map([["symA",a],["symB",b]]));
      symbolMessages(p,spec.kind === "symStrict" ? "===" : "==");
    } else {
      assert.equal(ctx.x,ctx.y,path);
      assert.equal(Object.getPrototypeOf(ctx.x),proto,path);
      assert.equal(Reflect.ownKeys(ctx.x).length,0,path);
      bindings(ctx,path,names,new Map([["x",ctx.x],["y",ctx.x]]));
    }
    p.finish(spec.probes);
    trace(row,mode,spec,source,t => symbols ? traceSymbols(t,path) : traceObjects(t,path,spec));
  };
});
