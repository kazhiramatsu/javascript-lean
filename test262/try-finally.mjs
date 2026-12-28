import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, instrument, makeObserver } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/completion-values-fn-finally-abrupt.js",{"sha256":"67cc09876139af0ab7562a0ef1265d04c2a58d26b3de84c79927c9e45be7681b","kind":"abrupt"}],
  ["test/language/statements/try/completion-values-fn-finally-normal.js",{"sha256":"bdfeff24b8a22b61da6d658d297ab99b16900356a716628c62d3f95d81e85efb","kind":"normal"}],
  ["test/language/statements/try/completion-values-fn-finally-return.js",{"sha256":"e5d15192edf61c61e8fc21c68f223571a7a0a809557cad5342d286829670af74","kind":"return"}],
]);

function scenario(kind,i) {
  if (kind === "abrupt") return { caught:i < 2 ? 1 : 0, error:"finally" };
  if (kind === "normal") return i === 2
    ? { caught:1, error:"catch" }
    : { caught:i, value:i === 0 ? "try" : "catch" };
  assert.equal(kind,"return");
  return { caught:i === 0 ? 0 : 1, value:"finally", extra:i === 2 };
}

function inspectCount(ctx,path,count,caught) {
  assert.equal(ctx.count,count,path);
  assert.deepEqual(Reflect.ownKeys(count),["catch","finally"],path);
  for (const [name,value] of [["catch",caught],["finally",1]]) {
    const d = Object.getOwnPropertyDescriptor(count,name);
    assert.equal(d.value,value,path);
    assert.ok(d.writable && d.configurable && d.enumerable,path);
  }
}

// An independent realm exposes the otherwise hidden writes and error messages.
// Its extra handlers leave the real harness and primary invocation untouched.
function detail(row,mode,spec,source) {
  instrument(row,mode,spec,source,other => {
    const { path } = row, writes = [], errors = [];
    const api = new Script("({assert, Test262Error})").runInContext(other,{ timeout:1000 });
    api.assert.throws = function(expected,fn) {
      assert.equal(expected,api.Test262Error,path);
      assert.throws(fn,error => {
        assert.equal(error.constructor,expected,path);
        errors.push(error.message);
        return true;
      });
    };
    let value;
    Object.defineProperty(other,"count",{
      configurable:true,enumerable:true,
      get() { return value; },
      set(obj) {
        assert.equal(value,undefined,path);
        for (const key of Reflect.ownKeys(obj)) writes.push([key,obj[key]]);
        value = new Proxy(obj,{
          set(target,key,n) {
            writes.push([key,n]);
            return Reflect.set(target,key,n);
          }
        });
      }
    });
    return result => {
      assert.equal(result,undefined,path);
      const expected = [], thrown = [];
      for (let i=0;i<3;i++) {
        const current = scenario(spec.kind,i);
        expected.push(["catch",0],["finally",0]);
        if (current.caught) expected.push(["catch",1]);
        expected.push(["finally",1]);
        if (current.error) thrown.push(current.error);
      }
      assert.deepEqual(writes,expected,path);
      assert.deepEqual(errors,thrown,path);
    };
  });
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row;
  for (const name of ["fn","count","e"]) assert.equal(name in ctx,false,path);
  const functions = new Set();
  let count,seen=0;
  for (const name of ["throws","sameValue"]) {
    ctx.assert[name] = new Proxy(ctx.assert[name],{
      apply(fn,receiver,args) {
        assert.ok(seen < 9,path);
        const task = scenario(spec.kind,Math.floor(seen/3)), pos=seen++%3;
        if (pos === 0) {
          if (!count) count=ctx.count;
          assert.equal(ctx.count,count,path);
          assert.equal(typeof ctx.fn,"function",path);
          assert.equal(ctx.fn.length,0,path);
          assert.equal(ctx.fn.name,"fn",path);
          assert.equal(functions.has(ctx.fn),false,path);
          functions.add(ctx.fn);
          if (task.error) {
            assert.equal(count.catch,0,path);
            assert.equal(count.finally,0,path);
            assert.equal(name,"throws",path);
            assert.equal(args[0],ctx.Test262Error,path);
            assert.equal(args[1],ctx.fn,path);
          } else {
            assert.equal(name,"sameValue",path);
            assert.equal(args[0],task.value,path);
            assert.equal(args[1],task.value,path);
            if (task.extra) assert.equal(args[2],ctx.fn,path);
          }
        } else {
          assert.equal(name,"sameValue",path);
          const n=pos === 1 ? task.caught : 1;
          assert.equal(args[0],n,path);
          assert.equal(args[1],n,path);
        }
        assert.equal(args.length,pos === 0 && task.extra ? 4 : 3,path);
        assert.equal(typeof args.at(-1),"string",path);
        const result=Reflect.apply(fn,receiver,args);
        assert.equal(result,undefined,path);
        inspectCount(ctx,path,count,task.caught);
        return result;
      }
    });
  }
  return result => {
    assert.equal(result,undefined,path);
    assert.equal(seen,9,path);
    assert.equal(functions.size,3,path);
    bindings(ctx,path,["count","fn","e"],new Map([["count",count],["fn",ctx.fn]]));
    detail(row,mode,spec,source);
  };
});
