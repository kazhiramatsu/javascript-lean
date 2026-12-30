import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/className.js",{"sha256":"cf32f590e33c6ed6218ebe3e9d3dbff4be3134b3c780724682cc0d749e6bb2f0","kind":"name","probes":260,"profile":"smClassLabels"}],
]);

// The repeated DeclWithGetterSetter probe is intentional. DeclWithComputed
// is defined in between and inspected separately after Script completion.
const steps = [
  ["Decl","Decl","value"],
  ["DeclWithFunc","DeclWithFunc","method"],
  ["DeclWithGetter","base","getter"],
  ["DeclWithSetter",undefined,"setter"],
  ["DeclWithGetterSetter","base","both"],
  ["DeclWithGetterSetter","base","both"],
  ["ExtendedDecl1","ExtendedDecl1","value"],
  ["ExtendedDecl1","Decl","absent"],
  ["ExtendedDecl2","extend","getter"],
  ["ExtendedDecl2","base","absent"],
  ["ExtendedDecl3",undefined,"setter"],
  ["ExtendedDecl3","base","absent"],
  ["Expr","Expr","value"],
  ["ExprWithGetter","base","getter"],
  ["ExprWithSetter",undefined,"setter"],
  ["ExprWithGetterSetter","base","both"],
  ["ExtendedExpr1","ExtendedExpr1","value"],
  ["ExtendedExpr1","Expr","absent"],
  ["ExtendedExpr2","extend","getter"],
  ["ExtendedExpr2","base","absent"],
  ["ExtendedExpr3",undefined,"setter"],
  ["ExtendedExpr3","base","absent"],
  ["Anon","","value"],
  ["AnonDefault","","value"],
  ["AnonWithGetter","base","getter"],
  ["AnonWithSetter",undefined,"setter"],
  ["AnonWithGetterSetter","base","both"],
  ["ExtendedAnon1","","value"],
  ["ExtendedAnonDefault","","value"],
  ["ExtendedAnon2","extend","getter"],
  ["ExtendedAnon2","base","absent"],
  ["ExtendedAnon3",undefined,"setter"],
  ["ExtendedAnon3","base","absent"],
  ["ExtendedExpr4","ExtendedExpr4","value"],
  ["ExtendedExpr4","","absent"],
  ["ExtendedExpr5","extend","getter"],
  ["ExtendedExpr5","base","absent"],
];

const parents = new Map([
  ["ExtendedDecl1","Decl"],
  ["ExtendedDecl2","DeclWithGetterSetter"],
  ["ExtendedDecl3","DeclWithGetterSetter"],
  ["ExtendedExpr1","Expr"],
  ["ExtendedExpr2","ExprWithGetterSetter"],
  ["ExtendedExpr3","ExprWithGetterSetter"],
  ["ExtendedAnon1","Anon"],
  ["ExtendedAnonDefault","Anon"],
  ["ExtendedAnon2","AnonWithGetterSetter"],
  ["ExtendedAnon3","AnonWithGetterSetter"],
  ["ExtendedExpr4","Anon"],
  ["ExtendedExpr5","AnonWithGetterSetter"],
]);

export const smClassLabels = makeObserver(cases,(ctx,{path},mode,spec) => {
  const original = ctx.Object.getOwnPropertyDescriptor;
  const actual = new Map(), seen = new Set(), missing = new Set();
  const calls = [];
  for (const [id,v,kind] of steps) {
    const first = kind === "method" ? "function" : v;
    calls.push(["same",first],["inspect",id,v,kind]);
    if (kind === "absent") calls.push(["same",undefined]);
    else if (kind === "value" || kind === "method") {
      for (const x of [true,first,false,true,false,false]) calls.push(["same",x]);
    } else {
      const getter = kind === "setter" ? undefined : v;
      const setter = kind === "getter" ? undefined : "function";
      for (const x of [false,true,getter,false,true,true,setter,false,true]) calls.push(["same",x]);
    }
  }
  let index = 0, checks = 0;
  function consume(op) {
    assert.ok(index < calls.length,path);
    const entry = calls[index++];
    assert.equal(op,entry[0],path);
    return entry;
  }
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(f,self,args) {
    assert.equal(self,ctx.assert,path);
    const [,v] = consume("same");
    assert.equal(args.length,2,path);
    for (const x of args) assert.equal(x,v,path);
    const result = Reflect.apply(f,self,args);
    assert.equal(result,undefined,path);
    checks++;
    return result;
  }});
  ctx.Object.getOwnPropertyDescriptor = new Proxy(original,{apply(f,self,args) {
    const [,id,v,kind] = consume("inspect");
    assert.equal(self,ctx.Object,path);
    assert.equal(args.length,2,path);
    const [owner,key] = args;
    assert.equal(key,"name",path);
    assert.equal(typeof owner,"function",path);
    if (actual.has(id)) assert.equal(owner,actual.get(id),path);
    else actual.set(id,owner);
    const d = Reflect.apply(f,self,args);
    if (kind === "absent") {
      assert.equal(d,undefined,path);
      assert.equal(missing.has(owner),false,path);
      missing.add(owner);
      return d;
    }
    assert.equal(Object.getPrototypeOf(d),ctx.Object.prototype,path);
    assert.equal(seen.has(d),false,path);
    seen.add(d);
    assert.equal(d.configurable,true,path);
    assert.equal(d.enumerable,false,path);
    if (kind === "method" || kind === "value") {
      assert.deepEqual(Reflect.ownKeys(d),["value","writable","enumerable","configurable"],path);
      assert.equal(d.writable,kind === "method",path);
      if (kind === "method") {
        assert.equal(typeof d.value,"function",path);
        assert.equal(d.value.name,"name",path);
        assert.equal(d.value.length,0,path);
      } else assert.equal(d.value,v,path);
    } else {
      assert.deepEqual(Reflect.ownKeys(d),["get","set","enumerable","configurable"],path);
      if (kind === "setter") assert.equal(d.get,undefined,path);
      else { assert.equal(d.get.name,"get name",path); assert.equal(d.get.length,0,path); }
      if (kind === "getter") assert.equal(d.set,undefined,path);
      else { assert.equal(d.set.name,"set name",path); assert.equal(d.set.length,1,path); }
    }
    return d;
  }});
  return result => {
    ctx.Object.getOwnPropertyDescriptor = original;
    assert.equal(result,undefined,path);
    assert.equal(index,calls.length,path);
    assert.equal(checks,spec.probes,path);
    assert.equal(seen.size,27,path);
    assert.equal(missing.size,10,path);
    assert.equal(actual.size,26,path);
    // Only fixed identifiers in the observer are evaluated in this realm.
    const read = id => new Script(id).runInContext(ctx,{timeout:1000});
    const computed = read("DeclWithComputed");
    const d = Object.getOwnPropertyDescriptor(computed,"name");
    assert.equal(d.get.name,"get name",path);
    assert.equal(d.set,undefined,path);
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,true,path);
    actual.set("DeclWithComputed",computed);
    assert.equal(new Set(actual.values()).size,27,path);
    for (const [id,C] of actual) {
      assert.equal(read(id),C,path);
      assert.equal(C.prototype.constructor,C,path);
      const parent = actual.get(parents.get(id));
      assert.equal(Object.getPrototypeOf(C),parent ?? ctx.Function.prototype,path);
      assert.equal(Object.getPrototypeOf(C.prototype),parent?.prototype ?? ctx.Object.prototype,path);
      assert.equal(Object.hasOwn(C,"name"),!missing.has(C),path);
      if (missing.has(C)) assert.ok(Object.hasOwn(parent,"name"),path);
    }
    assert.equal(read("testName").length,5,path);
    assert.equal(read("prop").length,0,path);
    assert.equal(read("tmp.value"),actual.get("ExtendedAnon3"),path);
  };
});
