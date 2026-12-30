import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, noFailure, bindings } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/class/name-binding/basic.js",{"sha256":"0f3cf6154c904c5a23576d994103bee4aa3735eaf25d1481c27b0988cf8b1a98","kind":"declare","probes":4,"profile":"classInnerName"}],
  ["test/language/statements/class/name-binding/const.js",{"sha256":"756232bc64384451fef62ebbf6edf8356e82d9e6853d6839211bc5d553852e13","kind":"reject","probes":8,"profile":"classInnerName"}],
  ["test/language/statements/class/name-binding/expression.js",{"sha256":"065e08d30e456a95cd7a33b0eea02dba4bb8d6a358276b8e050be285258d1d55","kind":"expression","probes":11,"profile":"classInnerName"}],
]);

function member(obj,kind,name,n,path) {
  const descriptor = Object.getOwnPropertyDescriptor(obj,name);
  assert.ok(descriptor,path);
  assert.equal(descriptor.configurable,true,path);
  assert.equal(descriptor.enumerable,false,path);
  if (kind === "value") assert.equal(descriptor.writable,true,path);
  const method = descriptor[kind];
  assert.equal(typeof method,"function",path);
  assert.equal(method.length,n,path);
  assert.equal(method.name,(kind === "value" ? "" : kind+" ")+name,path);
  assert.equal(Object.hasOwn(method,"prototype"),false,path);
  return method;
}

function classDefinition(c,fp,op,path) {
  assert.equal(typeof c,"function",path);
  assert.equal(c.name,"C",path);
  assert.equal(c.length,0,path);
  assert.equal(Object.getPrototypeOf(c),fp,path);
  assert.equal(Object.getPrototypeOf(c.prototype),op,path);
  assert.equal(c.prototype.constructor,c,path);
  assert.equal(Object.hasOwn(c,"m"),false,path);
  assert.equal(Object.hasOwn(c,"x"),false,path);
  return member(c.prototype,"value","m",0,path);
}

function denial(ctx,path,probes) {
  const type = ctx.TypeError;
  const fp = ctx.Function.prototype;
  const op = ctx.Object.prototype;
  const errors = [];
  const seen = [];
  assert.equal(Object.hasOwn(fp,"m"),false,path);
  // Only the fourth thunk has a member expression as its construct
  // expression. Preserve the undefined value of a missing property.
  function readM() {
    seen.push(this);
    return undefined;
  }
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,receiver,args) {
      const i = errors.length;
      assert.ok(i < probes,path);
      assert.equal(args.length,2,path);
      assert.equal(args[0],type,path);
      const thunk = args[1];
      assert.equal(typeof thunk,"function",path);
      assert.equal(thunk.length,0,path);
      let calls = 0;
      const checked = new Proxy(thunk,{
        apply(target,base,actual) {
          assert.equal(++calls,1,path);
          assert.equal(actual.length,0,path);
          const fourth = i === 3;
          if (fourth) {
            assert.equal(seen.length,0,path);
            Object.defineProperty(fp,"m",{get:readM,configurable:true});
          }
          try { Reflect.apply(target,base,actual); }
          catch (e) {
            assert.equal(Object.getPrototypeOf(e),type.prototype,path);
            assert.equal(e.constructor,type,path);
            assert.ok(!errors.includes(e),path);
            errors.push(e);
            throw e;
          } finally {
            if (fourth) {
              assert.equal(Reflect.deleteProperty(fp,"m"),true,path);
              assert.equal(Object.hasOwn(fp,"m"),false,path);
            }
          }
          assert.fail(path);
        }
      });
      const out = Reflect.apply(fn,receiver,[type,checked]);
      assert.equal(calls,1,path);
      assert.equal(out,undefined,path);
      assert.equal(errors.length,i+1,path);
      assert.equal(seen.length,i < 3 ? 0 : 1,path);
      if (i === 3) {
        const ctor = seen[0];
        classDefinition(ctor,fp,op,path);
        assert.deepEqual(Reflect.ownKeys(ctor.prototype),["constructor","m"],path);
        assert.equal(ctor.m,undefined,path);
      }
      return out;
    }
  });
  return () => {
    assert.equal(errors.length,probes,path);
    assert.equal(seen.length,1,path);
    assert.equal(Object.hasOwn(fp,"m"),false,path);
  };
}

function identity(ctx,path,kind,probes) {
  let ctor, n = 0;
  const slots = ["Cc","Cm","Cgx","Csx"];
  // A named expression executes four constructors and then its three
  // method/accessor bodies. Each inner comparison precedes its store.
  const after = new Map([[1,"Cc"],[4,"Cm"],[7,"Cgx"],[10,"Csx"]]);
  const fp = ctx.Function.prototype;
  const op = ctx.Object.prototype;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(n < probes,path);
      assert.equal(args.length,3,path);
      assert.equal(typeof args[2],"string",path);
      if (n === 0) {
        ctor = args[0];
        const regular = classDefinition(ctor,fp,op,path);
        const getter = member(ctor.prototype,"get","x",0,path);
        const setter = member(ctor.prototype,"set","x",1,path);
        assert.equal(new Set([regular,getter,setter]).size,3,path);
      }
      assert.equal(args[0],ctor,path);
      assert.equal(args[1],ctor,path);
      if (kind === "declare") assert.equal(ctx.C2,ctor,path);
      else {
        assert.equal(ctx.Cv,ctor,path);
        if (after.has(n)) assert.equal(ctx[after.get(n)],ctor,path);
        for (const [i,name] of after) {
          if (n < i) assert.equal(ctx[name],undefined,path);
        }
      }
      n++;
      return Reflect.apply(fn,receiver,args);
    }
  });
  return () => {
    assert.equal(n,probes,path);
    const names = kind === "declare" ? ["C2"] : [...slots,"Cv"];
    bindings(ctx,path,names,new Map(names.map(name => [name,ctor])));
    const expression = kind === "declare" ? "C" : "typeof C";
    assert.equal(new Script(expression).runInContext(ctx,{timeout:1000}),
      kind === "declare" ? ctor : "undefined",path);
  };
}

function monitor(ctx,{path},mode,{kind,probes}) {
  const finish = noFailure(ctx,path);
  const check = kind === "reject" ? denial(ctx,path,probes) : identity(ctx,path,kind,probes);
  return result => {
    finish();
    assert.equal(result,undefined,path);
    assert.equal(Object.hasOwn(ctx,"C"),false,path);
    check();
  };
}
export const classInnerName = makeObserver(cases,monitor);
