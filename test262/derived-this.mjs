import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/class/constructor-this-tdz-during-initializers.js",{"sha256":"4cd57860b77c19de8066f99b8cf63e269b981c3efbb34dfacb01190e030a95ec","kind":"field","probes":5,"profile":"derivedThis"}],
  ["test/language/statements/class/definition/this-access-restriction.js",{"sha256":"18eb4472810faf7f908c2d14f70b6134712861b576b525bade52cf2346722a41","kind":"access","probes":6,"profile":"derivedThis"}],
  ["test/language/statements/class/definition/this-check-ordering.js",{"sha256":"f10aa14bb8d954d42cd131f53284478896f69e5c487f7a35aeaa6b9fa3433106","kind":"order","probes":13,"profile":"derivedThis"}],
]);

function monitor(ctx,{path},mode,{kind,probes}) {
  const finish = noFailure(ctx,path);
  const Ref = ctx.ReferenceError;
  const empty = ctx.Object;
  const read = name => new Script(name,{filename:"inspect-derived-this.js"})
    .runInContext(ctx,{timeout:1000});
  const counts = [1,0,1];
  const checks = kind === "order" ?
    [1,...counts.flatMap(n => [true,n,1,null])] : [];
  let first, probe, comparisons = 0, seen = 0;
  const errors = [];
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.notEqual(kind,"order",path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],Ref,path);
      const thunk = args[1];
      assert.equal(typeof thunk,"function",path);
      assert.equal(thunk.length,0,path);
      if (kind === "field") {
        if (seen === 0) probe = thunk;
        assert.equal(thunk,probe,path);
        assert.equal(ctx.probeCtorThis,probe,path);
        assert.equal(Object.hasOwn(thunk,"prototype"),false,path);
        for (const name of ["thisDuringField","thisFromProbe","thisDuringCtor","instance"]) {
          assert.equal(ctx[name],undefined,path);
        }
      }
      let calls = 0;
      const inspected = new Proxy(thunk,{
        apply(target,base,actual) {
          assert.equal(++calls,1,path);
          assert.equal(actual.length,0,path);
          try { Reflect.apply(target,base,actual); }
          catch (e) {
            assert.equal(Object.getPrototypeOf(e),Ref.prototype,path);
            assert.equal(e.constructor,Ref,path);
            assert.ok(!errors.includes(e),path);
            errors.push(e);
            throw e;
          }
          assert.fail(path);
        }
      });
      const output = Reflect.apply(fn,receiver,[Ref,inspected]);
      assert.equal(output,undefined,path);
      assert.equal(calls,1,path);
      assert.equal(errors.length,++seen,path);
      return output;
    }
  });
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.notEqual(kind,"access",path);
      assert.equal(args[0],args[1],path);
      if (kind === "field") {
        assert.equal(args.length,2,path);
        assert.equal(seen,2,path);
        const source = ["thisDuringField","thisFromProbe","thisDuringCtor"][comparisons];
        assert.equal(args[0],ctx[source],path);
        assert.equal(args[0],ctx.instance,path);
      } else {
        assert.equal(args.length,3,path);
        assert.equal(typeof args[2],"string",path);
        const value = checks[comparisons];
        assert.equal(ctx.baseCalled,1,path);
        assert.equal(ctx.fCalled,comparisons ? counts[Math.floor((comparisons-1)/4)] : 0,path);
        if (value === null) {
          assert.equal(typeof args[0],"object",path);
          assert.ok(args[0],path);
          if (first === undefined) first = args[0];
          assert.equal(args[0],first,path);
        } else assert.equal(args[0],value,path);
      }
      comparisons++;
      const output = Reflect.apply(fn,receiver,args);
      assert.equal(output,undefined,path);
      return output;
    }
  });
  return result => {
    finish();
    assert.equal(seen+comparisons,probes,path);
    assert.equal(seen,kind === "access" ? 6 : kind === "field" ? 2 : 0,path);
    const parent = read("Base");
    assert.equal(Object.hasOwn(ctx,"Base"),false,path);
    assert.equal(Object.getPrototypeOf(parent.prototype),empty.prototype,path);
    if (kind === "access") {
      const ctors = ["C1","C2","C3"].map(read);
      assert.equal(new Set(ctors).size,3,path);
      assert.equal(new Set(ctors.map(c => c.prototype)).size,3,path);
      for (const child of ctors) {
        assert.equal(Object.getPrototypeOf(child),empty,path);
        assert.equal(Object.getPrototypeOf(child.prototype),empty.prototype,path);
      }
      assert.equal(Object.getPrototypeOf(result),ctors[2].prototype,path);
      assert.equal(Reflect.ownKeys(result).length,0,path);
      return;
    }
    const child = kind === "order" ? read("Subclass1") : ctx.C;
    assert.equal(Object.getPrototypeOf(child),parent,path);
    assert.equal(Object.getPrototypeOf(child.prototype),parent.prototype,path);
    if (kind === "order") {
      assert.equal(result,first,path);
      assert.equal(Object.getPrototypeOf(first),child.prototype,path);
      assert.equal(Reflect.ownKeys(first).length,0,path);
      assert.equal(typeof ctx.f,"function",path);
      bindings(ctx,path,["baseCalled","fCalled","f"],
        new Map([["baseCalled",1],["fCalled",1],["f",ctx.f]]));
      return;
    }
    const obj = ctx.instance;
    assert.equal(result,undefined,path);
    assert.equal(Object.getPrototypeOf(obj),child.prototype,path);
    assert.equal(Reflect.ownKeys(obj).length,1,path);
    assert.deepEqual(Object.getOwnPropertyDescriptor(obj,"field"),
      {value:obj,writable:true,enumerable:true,configurable:true},path);
    const values = new Map([["probeCtorThis",probe],["C",child],["instance",obj],
      ["thisDuringField",obj],["thisFromProbe",obj],["thisDuringCtor",obj]]);
    bindings(ctx,path,[...values.keys()],values);
  };
}

export const derivedThis = makeObserver(cases,monitor);
