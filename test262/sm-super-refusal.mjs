import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, sameChecks } from "./try-flow.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

const cases = new Map([
  ["test/staging/sm/class/superPropNoOverwriting.js",{"sha256":"1a99343b67b918a2100c8b5ee27c5c20a845f64f8ee3a2a4b746f598eba2ca7b","kind":"own","probes":4,"profile":"smSuperRefusal"}],
  ["test/staging/sm/class/superPropStrictAssign.js",{"sha256":"33602b6fe296f9c4e3d4f06eeba7d1728f1836b5cd1a98ac23b2bf4a21a71747","kind":"inherited","probes":1,"profile":"smSuperRefusalSloppy"}],
]);

function setup(ctx,{path},mode,spec) {
  const own = spec.kind === "own";
  if (!own) assert.equal(mode,"sloppy",path);
  const root = ctx.Object.prototype;
  const expected = own ? [1,15,undefined,20] : [undefined];
  const captured = [];
  let receiver;
  const original = ctx.Object.defineProperty;
  ctx.Object.defineProperty = new Proxy(original,{
    apply(fn,self,args) {
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,3,path);
      const i = captured.length;
      assert.ok(i < spec.probes,path);
      const [obj,name,d] = args;
      assert.equal(name,own ? "prop" + (i+1) : "prop",path);
      if (i === 0) receiver = obj;
      assert.equal(receiver,obj,path);
      assert.equal(Object.hasOwn(receiver,name),false,path);
      assert.equal(Object.getPrototypeOf(d),root,path);
      const fields = own ? [
        ["configurable","writable","value"],["configurable","get"],
        ["configurable","set"],["configurable","get","set"],
      ][i] : ["writable"];
      assert.deepEqual(Reflect.ownKeys(d),fields,path);
      const out = Reflect.apply(fn,self,args);
      assert.equal(out,receiver,path);
      const desc = Object.getOwnPropertyDescriptor(obj,name);
      assert.equal(desc.enumerable,false,path);
      assert.equal(desc.configurable,own,path);
      if (fields.includes("writable")) {
        assert.equal(desc.value,expected[i],path);
        assert.equal(desc.writable,false,path);
      } else {
        for (const key of ["get","set"]) {
          assert.equal(desc[key],d[key],path);
          if (fields.includes(key)) {
            assert.equal(typeof desc[key],"function",path);
            assert.equal(desc[key].length,key === "get" ? 0 : 1,path);
            assert.equal(desc[key].name,key,path);
          }
        }
      }
      captured.push([name,desc]);
      return out;
    }
  });
  const checked = sameChecks(ctx,path,expected.map(v=>[v,v]));
  const caught = observeClassThrows(ctx,path,Array(spec.probes).fill(ctx.TypeError),fn => {
    assert.equal(captured.length,spec.probes,path);
    assert.equal(Object.hasOwn(fn,"prototype"),false,path);
    assert.equal(receiver,own ? ctx.x : root,path);
  });
  return result => {
    ctx.Object.defineProperty = original;
    checked();
    caught();
    assert.equal(result,undefined,path);
    assert.equal(captured.length,spec.probes,path);
    if (own) {
      const cls = new Script("X").runInContext(ctx,{timeout:1000});
      assert.equal(Object.getPrototypeOf(receiver),cls.prototype,path);
      assert.equal(Object.getPrototypeOf(cls.prototype),root,path);
      assert.deepEqual(Reflect.ownKeys(receiver),captured.map(([key])=>key),path);
    }
    for (const [key,desc] of captured) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(receiver,key),desc,path);
      if (own) assert.equal(Object.hasOwn(root,key),false,path);
    }
  };
}
const profile = name => makeObserver(new Map([...cases].filter(([,v])=>v.profile === name)),setup);
export const smSuperRefusal = profile("smSuperRefusal");
export const smSuperRefusalSloppy = profile("smSuperRefusalSloppy");
