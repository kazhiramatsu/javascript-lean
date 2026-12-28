import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/throw/S12.13_A2_T7.js",{"sha256":"a3d5a2482bd36a8fdf185b5c33737583f4d42c0105a46b37f14f5ae1766dfdb7","kind":"direct","probes":3}],
  ["test/language/statements/throw/S12.13_A3_T4.js",{"sha256":"70b3d98b41a8b67a1394d6055bf5aa4dc41459a3bbb8c32a630bde04d7fa3157","kind":"derived","probes":15}],
  ["test/language/statements/try/S12.14_A18_T7.js",{"sha256":"c5c0a80784271c1b443adb928f98ec359f7592c33e313521f28ea1ba3b4a10a2","kind":"both","probes":18}],
]);

const left=["Saab","Volvo","BMW"], right=["Mercedes","Jeep","Suzuki"];

function checkArray(path,value,expected) {
  assert.ok(Array.isArray(value),path);
  assert.equal(value.length,expected.length,path);
  assert.deepEqual(Reflect.ownKeys(value),[...expected.keys()].map(String).concat("length"),path);
  for (let i=0;i<expected.length;i++) {
    const d=Object.getOwnPropertyDescriptor(value,i);
    assert.equal(d.value,expected[i],path);
    assert.ok(d.writable && d.configurable && d.enumerable,path);
  }
}

function indices(kind) {
  const expected=[];
  function range(start) {
    expected.push(["set","i",start]);
    for (let i=start;i<start+3;i++) {
      // Guard, e[i], source[i-offset], postfix increment.
      for (let j=0;j<4;j++) expected.push(["get","i",i]);
      expected.push(["set","i",i+1]);
    }
    expected.push(["get","i",start+3]);
  }
  if (kind !== "derived") range(0);
  if (kind !== "direct") {
    range(0);
    range(3);
    range(0);
    range(0);
    range(3);
  }
  return expected;
}

function effects(row,mode,spec,source) {
  instrument(row,mode,spec,source,other => {
    const {path}=row, events=indices(spec.kind);
    const done=counters(other,path,["i"],events);
    const ctor=new Script("Array").runInContext(other,{timeout:1000});
    const arrays=[],joins=[],order=[];
    other.Array=new Proxy(ctor,{
      construct(fn,args,target) {
        const v=Reflect.construct(fn,args,target);
        const fresh=arrays.length>=2;
        const expected=fresh ? right : [];
        assert.equal(args.length,expected.length,path);
        for (let i=0;i<args.length;i++) assert.equal(args[i],expected[i],path);
        checkArray(path,v,expected);
        arrays.push(v);
        order.push(fresh ? "new" : "empty");
        return v;
      }
    });
    ctor.prototype.concat=new Proxy(ctor.prototype.concat,{
      apply(fn,receiver,args) {
        assert.equal(receiver,arrays[0],path);
        assert.equal(args.length,1,path);
        assert.equal(args[0],arrays[joins.length===0 ? 1 : 3],path);
        checkArray(path,receiver,left);
        checkArray(path,args[0],right);
        const value=Reflect.apply(fn,receiver,args);
        checkArray(path,value,[...left,...right]);
        joins.push(value);
        order.push("concat");
        return value;
      }
    });
    return value => {
      assert.equal(value,undefined,path);
      done();
      assert.equal(other.mycars,arrays[0],path);
      assert.equal(other.mycars2,arrays[1],path);
      assert.deepEqual(order,spec.kind === "direct" ? ["empty","empty"] :
        ["empty","empty","concat","new","new","concat"],path);
      assert.equal(new Set([...arrays,...joins]).size,arrays.length+joins.length,path);
      assert.equal(events.filter(([op])=>op === "set").length,spec.probes+spec.probes/3,path);
    };
  });
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row, names=["mycars","mycars2","i","e"];
  for (const name of names) assert.equal(name in ctx,false,path);
  const passed=noFailure(ctx,path);
  return value => {
    assert.equal(value,undefined,path);
    passed();
    checkArray(path,ctx.mycars,left);
    checkArray(path,ctx.mycars2,right);
    assert.notEqual(ctx.mycars,ctx.mycars2,path);
    bindings(ctx,path,names,new Map([["mycars",ctx.mycars],["mycars2",ctx.mycars2],
      ["i",spec.kind === "direct" ? 3 : 6]]));
    effects(row,mode,spec,source);
  };
});
