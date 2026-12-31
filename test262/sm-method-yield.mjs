import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";
import { constructorErrors } from "./sm-method-grammar.mjs";
import { pinned } from "./function-checked.mjs";

const cases = new Map([
  ["test/staging/sm/class/methDefnGen.js",{"sha256":"3ed7be6823afda125fc4bc998e975ff6e8ebbb63335b82ace62271531af6263f","kind":"generator","probes":41,"profile":"smMethodYield","dynamic":true}],
]);

const gate = pinned(cases, new Map([
  ["smMethodYield", { flags: [], modes: ["sloppy", "strict"] }]
]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smMethodYield") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}

const values = [false,1,false,2,true,2,3,true,1,1];
const pulls = [
  [0,[],false,1],
  [2,["hello"],false,2],
  [4,["world"],true,null],
  [8,[],false,1],
  [9,[],true,1]
];

export const smMethodYield = makeObserver(cases,(ctx,row,mode,spec,source) => {
  gate.requireSource(row,spec,source);
  const { path } = row;
  const g = new Script("Object.getPrototypeOf((function*(){}).prototype)")
    .runInContext(ctx,{timeout:1000});
  const original = g.next;
  const dynamic = constructorErrors(ctx,path,source,30);
  const iterators = new Set(), results = new Set(), methods = new Set();
  let checks = 0, requests = 0, last, literal;
  const finishErrors = observeClassThrows(ctx,path,
    [...Array(30).fill(ctx.SyntaxError),ctx.TypeError],(callback,index) => {
      assert.equal(callback.length,0,path);
      if (index < 30) {
        assert.equal(checks,0,path);
        assert.equal(requests,0,path);
        assert.equal(index,dynamic.count(),path);
        dynamic.arm();
      } else {
        assert.equal(dynamic.count(),30,path);
        assert.equal(checks,10,path);
        assert.equal(requests,5,path);
        assert.ok(!methods.has(ctx.a.g),path);
        assert.equal(ctx.a.g.length,0,path);
        assert.ok(Object.hasOwn(ctx.a.g,"prototype"),path);
        assert.equal(Object.getPrototypeOf(ctx.a.g.prototype),g,path);
      }
    });
  g.next = new Proxy(original,{apply(fn,it,args) {
    assert.equal(dynamic.count(),30,path);
    assert.ok(requests < pulls.length,path);
    const [before,input,done,value] = pulls[requests];
    assert.equal(checks,before,path);
    assert.deepEqual([...args],input,path);
    const m = requests < 3 ? ctx.b.g : ctx.a.b;
    if (requests < 3) assert.equal(it,ctx.it,path);
    assert.equal(m.length,requests < 3 ? 0 : 1,path);
    assert.equal(m.name,requests < 3 ? "g" : "b",path);
    assert.equal(Object.getPrototypeOf(m.prototype),g,path);
    assert.equal(Object.getPrototypeOf(it),m.prototype,path);
    assert.equal(iterators.has(it),requests === 1 || requests === 2,path);
    assert.equal(methods.has(m),requests === 1 || requests === 2,path);
    iterators.add(it);
    methods.add(m);
    const out = Reflect.apply(fn,it,args);
    assert.ok(!results.has(out),path);
    results.add(out);
    assert.equal(Object.getPrototypeOf(out),ctx.Object.prototype,path);
    assert.equal(out.done,done,path);
    if (requests === 2) {
      last = out;
      literal = out.value;
      assert.equal(Object.getPrototypeOf(literal),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(literal),["hello","world"],path);
      for (const [name,n] of [["hello",2],["world",3]]) {
        const d = Object.getOwnPropertyDescriptor(literal,name);
        assert.ok(d.enumerable && d.configurable && d.writable,path);
        assert.equal(d.value,n,path);
      }
    } else assert.equal(out.value,value,path);
    requests++;
    return out;
  }});
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    assert.equal(self,ctx.assert,path);
    assert.equal(dynamic.count(),30,path);
    assert.ok(checks < values.length,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],values[checks],path);
    assert.equal(args[1],values[checks],path);
    checks++;
    return Reflect.apply(fn,self,args);
  }});
  return output => {
    g.next = original;
    finishErrors();
    dynamic.finish();
    assert.equal(output,undefined,path);
    assert.equal(checks+31,spec.probes,path);
    assert.equal(methods.size,3,path);
    assert.equal(iterators.size,3,path);
    assert.equal(results.size,5,path);
    assert.equal(ctx.next,last,path);
    assert.equal(ctx.next.value,literal,path);
    assert.ok(Object.hasOwn(ctx.b.g,"prototype"),path);
  };
});
