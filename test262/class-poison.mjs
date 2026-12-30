import assert from "node:assert/strict";
import { Script } from "node:vm";
import { instrument, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/class/restricted-properties.js",{"sha256":"fd1890aee5b22546f3d22a8e83ad878cd477ab941f83a050525c27f302426df6","kind":"expression","probes":12,"profile":"classPoison"}],
  ["test/language/statements/class/restricted-properties.js",{"sha256":"60cda5cb905e37635a6f028bfda0ca4ea4912b8436674816aa20f84530e375ed","kind":"declaration","probes":12,"profile":"classPoison"}],
  ["test/language/statements/class/strict-mode/arguments-callee.js",{"sha256":"e8678708ed08c650d83549eef759e214eec3be8fe55394cf9a25366c407f6e43","kind":"heritage","probes":2,"profile":"classPoison"}],
]);

const own = Object.hasOwn;
const proto = Object.getPrototypeOf;
const desc = Object.getOwnPropertyDescriptor;
const fields = ["caller","arguments"];

function capture(ctx,path,fn,args,errors) {
  assert.equal(args.length,0,path);
  try { Reflect.apply(fn,undefined,args); }
  catch (e) {
    assert.equal(proto(e),ctx.TypeError.prototype,path);
    assert.equal(e.constructor,ctx.TypeError,path);
    assert.ok(!errors.includes(e),path);
    errors.push(e);
    return e;
  }
  assert.fail(path);
}

function globals(ctx,path,kind) {
  const ordinary = kind === "heritage";
  const [Base,Sub] = ordinary ? [proto(ctx.D),ctx.D] :
    new Script("[BaseClass,SubClass]").runInContext(ctx,{timeout:1000});
  assert.equal(typeof Base,"function",path);
  assert.equal(typeof Sub,"function",path);
  assert.equal(proto(Sub),Base,path);
  assert.equal(proto(Base),ctx.Function.prototype,path);
  assert.equal(proto(Sub.prototype),Base.prototype,path);
  assert.equal(proto(Base.prototype),ctx.Object.prototype,path);
  assert.equal(Sub.prototype.constructor,Sub,path);
  assert.equal(Base.prototype.constructor,Base,path);
  assert.equal(desc(Base,"prototype").writable,ordinary,path);
  assert.equal(desc(Sub,"prototype").writable,false,path);
  for (const key of fields) {
    assert.equal(own(Base,key),false,path);
    assert.equal(own(Sub,key),false,path);
  }
  const entries = ordinary ? [["D",Sub]] : [["BaseClass",Base],["SubClass",Sub]];
  for (const [name,value] of entries) {
    if (kind === "declaration") assert.equal(own(ctx,name),false,path);
    else assert.deepEqual(desc(ctx,name),{value,writable:true,enumerable:true,configurable:false},path);
  }
  return [Base,Sub];
}

// This additional realm records forwarding identities, including each
// fresh setter value. A throw from arguments.callee cannot use either
// inherited accessor. Restore the slots immediately after the final throw.
function operations(ctx,path,spec) {
  const protoFn = ctx.Function.prototype;
  const events = [];
  const errors = [];
  const harness = new Script("assert").runInContext(ctx,{timeout:1000});
  const saved = fields.map(k=>[k,desc(protoFn,k)]);
  for (const [key,d] of saved) {
    assert.equal(d.enumerable,false,path);
    assert.equal(d.configurable,true,path);
    function forward(which) {
      assert.equal(typeof d[which],"function",path);
      return new Proxy(d[which],{
        apply(fn,receiver,argv) {
          try { Reflect.apply(fn,receiver,argv); }
          catch (error) {
            events.push({key,which,receiver,args:[...argv],error});
            throw error;
          }
          assert.fail(path);
        }
      });
    }
    Object.defineProperty(protoFn,key,{...d,get:forward("get"),set:forward("set")});
  }
  const heritage = spec.kind === "heritage";
  const total = heritage ? 2 : 8;
  harness.throws = (Type,fn) => {
    assert.equal(Type,ctx.TypeError,path);
    capture(ctx,path,fn,[],errors);
    if (errors.length === total) {
      for (const [key,d] of saved) Object.defineProperty(protoFn,key,d);
    }
  };
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(errors.length,total,path);
    const [base,sub] = globals(ctx,path,spec.kind);
    assert.equal(events.length,heritage ? 1 : 8,path);
    const targets = new Set();
    events.forEach(({key,which,receiver,args,error},i)=>{
      assert.equal(receiver,i<4 ? base : sub,path);
      assert.equal(key,heritage ? "arguments" : fields[(i>>1)%2],path);
      assert.equal(which,i%2 ? "set" : "get",path);
      assert.equal(error,errors[i],path);
      assert.equal(args.length,i%2,path);
      if (i%2) {
        assert.equal(proto(args[0]),ctx.Object.prototype,path);
        assert.equal(Reflect.ownKeys(args[0]).length,0,path);
        targets.add(args[0]);
      }
    });
    assert.equal(targets.size,heritage ? 0 : 4,path);
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  const heritage = spec.kind === "heritage";
  const errors = [];
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,base,args) {
      assert.equal(heritage,false,path);
      assert.ok(seen%6<2,path);
      assert.equal(args.length,3,path);
      assert.equal(args[0],false,path);
      assert.equal(args[1],false,path);
      assert.equal(args[2],'No "'+fields[seen%6]+'" own property',path);
      seen++;
      return Reflect.apply(fn,base,args);
    }
  });
  ctx.assert.throws = new Proxy(ctx.assert.throws,{
    apply(fn,base,args) {
      assert.equal(args.length,2,path);
      assert.equal(args[0],ctx.TypeError,path);
      assert.ok(heritage || seen%6>=2,path);
      const before = errors.length;
      const thunk = new Proxy(args[1],{
        apply(target,receiver,argv) {
          assert.equal(receiver,undefined,path);
          throw capture(ctx,path,target,argv,errors);
        }
      });
      const result = Reflect.apply(fn,base,[args[0],thunk]);
      assert.equal(errors.length,before+1,path);
      assert.equal(result,undefined,path);
      seen++;
      return result;
    }
  });
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(seen,spec.probes,path);
    assert.equal(errors.length,heritage ? 2 : 8,path);
    globals(ctx,path,spec.kind);
    instrument(row,mode,spec,source,aux=>operations(aux,path,spec));
  };
}
export const classPoison = makeObserver(cases,monitor);
