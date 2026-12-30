import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/class/definition/this-access-restriction-2.js",{"sha256":"4c1ba85301c06f82bc9443747329223856ee23eac8f5ebbd0ca9fe883eb261e2","kind":"replace","probes":15,"profile":"derivedReturn"}],
]);

function monitor(ctx,{path},mode,{probes}) {
  const finish = noFailure(ctx,path);
  const obj = ctx.Object;
  const read = name => new Script(name,{filename:"inspect-class-return.js"})
    .runInContext(ctx,{timeout:1000});
  const expected = [3,true,1,undefined,false,1,undefined,false,true,true,3,3];
  const throws = [ctx.TypeError,ctx.TypeError,ctx.ReferenceError];
  const errors = [];
  let n = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.equal(errors.length,0,path);
      assert.ok(n < expected.length,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],expected[n],path);
      assert.equal(args[1],expected[n],path);
      assert.equal(typeof args[2],"string",path);
      n++;
      const result = Reflect.apply(fn,receiver,args);
      assert.equal(result,undefined,path);
      return result;
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      assert.equal(n,expected.length,path);
      const index = errors.length;
      assert.ok(index < throws.length,path);
      const ctor = throws[index];
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctor,path);
      const thunk = args[1];
      assert.equal(typeof thunk,"function",path);
      assert.equal(thunk.length,0,path);
      let calls = 0;
      const inspected = new Proxy(thunk,{
        apply(target,base,actual) {
          assert.equal(++calls,1,path);
          assert.equal(actual.length,0,path);
          try { Reflect.apply(target,base,actual); }
          catch (e) {
            assert.equal(Object.getPrototypeOf(e),ctor.prototype,path);
            assert.equal(e.constructor,ctor,path);
            assert.ok(!errors.includes(e),path);
            errors.push(e);
            throw e;
          }
          assert.fail(path);
        }
      });
      const output = Reflect.apply(fn,receiver,[ctor,inspected]);
      assert.equal(output,undefined,path);
      assert.equal(calls,1,path);
      assert.equal(errors.length,index+1,path);
      return output;
    }
  });
  return result => {
    finish();
    assert.equal(result,undefined,path);
    assert.equal(n,expected.length,path);
    assert.equal(errors.length,throws.length,path);
    assert.equal(n+errors.length,probes,path);
    const names = ["Base","Subclass","Subclass2","BadSubclass"];
    const classes = names.map(read);
    const arities = [2,2,1,0];
    assert.equal(new Set(classes).size,4,path);
    assert.equal(new Set(classes.map(c => c.prototype)).size,4,path);
    for (const [i,c] of classes.entries()) {
      assert.equal(Object.hasOwn(ctx,names[i]),false,path);
      assert.equal(c.name,names[i],path);
      assert.equal(c.length,arities[i],path);
      assert.equal(c.prototype.constructor,c,path);
      assert.equal(Object.getPrototypeOf(c),i ? classes[0] : ctx.Function.prototype,path);
      assert.equal(Object.getPrototypeOf(c.prototype),i ? classes[0].prototype : obj.prototype,path);
    }
    const values = new Map([["b",ctx.b],["s",ctx.s],["s2",ctx.s2],["s3",ctx.s3]]);
    bindings(ctx,path,[...values.keys()],values);
    assert.equal(new Set(values.values()).size,4,path);
    for (const [key,x] of values) {
      assert.equal(Object.getPrototypeOf(x),obj.prototype,path);
      assert.deepEqual(Reflect.ownKeys(x),["prp"],path);
      assert.deepEqual(Object.getOwnPropertyDescriptor(x,"prp"),
        {value:key === "s" ? 1 : 3,writable:true,enumerable:true,configurable:true},path);
      assert.equal("prp1" in x,false,path);
    }
  };
}

export const derivedReturn = makeObserver(cases,monitor);
