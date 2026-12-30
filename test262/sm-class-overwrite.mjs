import assert from "node:assert/strict";
import { pinned } from "./function-checked.mjs";
import { makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/staging/sm/class/methodOverwrites.js",{"sha256":"904898ba2bedd89d283f7b4e57dbd60e19926990250c2858f9ee2b71cca4f375","kind":"overwrite","probes":16,"profile":"smClassOverwrite","dynamic":true}],
]);


const gate = pinned(cases, new Map([
  ["smClassOverwrite", { flags: [], modes: ["sloppy", "strict"] }]
]));
export const permitsEval = (row, profile) =>
  row.features?.length === 0 && gate.permitsEval(row, profile);
export function verifyEval(row, profile, harness) {
  if (profile !== "smClassOverwrite") return false;
  assert.deepEqual(row.features, [], row.path);
  return gate.verifyEval(row, profile, harness);
}


const expected = [2,3,5,6,8,10,11,12];

export const smClassOverwrite = makeObserver(cases,(ctx,row,mode,spec,source) => {
  gate.requireSource(row,spec,source);
  const {path} = row;
  const Original = ctx.Function;
  const targetObjects = new Set(), functions = new Set(), receivers = new Set();
  const log = [];
  let i = 0;
  const watched = new Proxy(Original,{
    apply() { assert.fail("unexpected standalone Function call " + path); },
    construct(C,args,newTarget) {
      assert.equal(newTarget,watched,path);
      assert.equal(i % 8,7,path);
      assert.equal(ctx.result,11,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],"result += 1",path);
      const f = Reflect.construct(C,args,newTarget);
      assert.equal(f.name,"anonymous",path);
      assert.equal(f.length,0,path);
      assert.equal(Object.getPrototypeOf(f),Original.prototype,path);
      assert.equal(ctx.result,11,path);
      functions.add(f);
      log.push("create");
      return new Proxy(f,{apply(fn,self,argv) {
        assert.equal(argv.length,0,path);
        assert.equal(i % 8,7,path);
        assert.equal(ctx.result,11,path);
        assert.equal(Object.getPrototypeOf(self).constructor.name,"f",path);
        assert.equal(Object.hasOwn(self,"method"),false,path);
        const d = Object.getOwnPropertyDescriptor(Object.getPrototypeOf(self),"method");
        assert.equal(d.get.name,"get method",path);
        assert.equal(d.set,undefined,path);
        assert.equal(Object.hasOwn(d,"value"),false,path);
        assert.equal(d.configurable,true,path);
        assert.equal(d.enumerable,false,path);
        receivers.add(self);
        const result = Reflect.apply(fn,self,argv);
        assert.equal(result,undefined,path);
        assert.equal(ctx.result,12,path);
        log.push("invoke");
        return result;
      }});
    }
  });
  ctx.Function = watched;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{apply(fn,self,args) {
    const at = i++ % 8;
    assert.equal(self,ctx.assert,path);
    assert.equal(args.length,2,path);
    assert.equal(args[0],expected[at],path);
    assert.equal(args[1],args[0],path);
    assert.equal(ctx.result,args[0],path);
    if (at < 4) {
      const x = at < 2 ? ctx.aInst : ctx.bInst;
      const p = Object.getPrototypeOf(x);
      assert.equal(Object.getPrototypeOf(p),ctx.Object.prototype,path);
      const method = Object.getOwnPropertyDescriptor(p,"constructor");
      assert.equal(Object.hasOwn(x,"constructor"),false,path);
      assert.equal(method.value,x.constructor,path);
      assert.equal(method.value.name,"constructor",path);
      assert.equal(Object.hasOwn(method.value,"prototype"),false,path);
      assert.ok(method.writable && method.configurable && !method.enumerable,path);
      assert.equal(targetObjects.has(x),at % 2 === 1,path);
      targetObjects.add(x);
    }
    const result = Reflect.apply(fn,self,args);
    assert.equal(result,undefined,path);
    log.push(args[0]);
    return result;
  }});
  return result => {
    ctx.Function = Original;
    const once = [2,3,5,6,8,10,11,"create","invoke",12];
    assert.equal(result,undefined,path);
    assert.equal(i,spec.probes,path);
    assert.equal(targetObjects.size,4,path);
    assert.equal(functions.size,2,path);
    assert.equal(receivers.size,2,path);
    assert.equal(ctx.result,12,path);
    assert.deepEqual(log,once.concat(once),path);
  };
});
