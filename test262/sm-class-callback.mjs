// The primary execution keeps the native callbacks unwrapped. A fresh
// realm checks the comparison precondition and complete argument lists.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";
import { scripts } from "./function-checked.mjs";
import { observeClassThrows } from "./sm-class-loop.mjs";

export const smClassCallbackProfile = "smClassCallback";
const path = "test/staging/sm/class/bytecodePatternMatching.js";
const digest = "982d83b9f608dbe25d290764ecc8fd5ddabc50bdab9d0383cc72e5b52b65fdd5";

export function validateSmClassCallback(row,profile) {
  assert.equal(profile,smClassCallbackProfile,path);
  assert.equal(row.path,path,path);
  assert.equal(row.sha256,digest,path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.features,row.includes,row.harness],
    ["positive",null,[],["sloppy","strict"],[],[],[...scripts.keys()]],path);
}

function instrument(ctx) {
  const string = ctx.String.prototype;
  const array = ctx.Array.prototype;
  const regex = ctx.RegExp.prototype;
  const flags = Object.getOwnPropertyDescriptor(regex,"flags").get;
  const func = ctx.Function.prototype;
  const exceptional = ctx.TypeError.prototype;
  const restore = [];
  const attempted = [], caught = [], methods = [], callbacks = [];
  const finish = observeClassThrows(ctx,path,[ctx.TypeError,ctx.TypeError],(_,i) => {
    assert.equal(i,caught.length,path);
    attempted.push(i);
  });
  function hook(base,key,i) {
    const d = Object.getOwnPropertyDescriptor(base,key);
    restore.push(() => Object.defineProperty(base,key,d));
    const replace = i === 0;
    Object.defineProperty(base,key,{...d,value:new Proxy(d.value,{
      apply(native,self,args) {
        assert.equal(methods.length,i,path);
        assert.equal(attempted.length,i+1,path);
        methods.push(key);
        assert.equal(args.length,replace ? 2 : 1,path);
        if (replace) {
          assert.equal(self,"a",path);
          assert.equal(Object.getPrototypeOf(args[0]),regex,path);
          assert.equal(Reflect.apply(flags,args[0],[]),"",path);
          assert.equal(args[0].lastIndex,0,path);
        } else {
          assert.equal(Object.getPrototypeOf(self),array,path);
          assert.deepEqual([...self],[1,2,3],path);
        }
        const f = args.at(-1);
        assert.equal(f.name,"X",path);
        assert.equal(f.length,i+1,path);
        assert.equal(Object.getPrototypeOf(f),func,path);
        assert.equal(f.prototype.constructor,f,path);
        assert.ok(!callbacks.includes(f),path);
        let thrown;
        const observed = new Proxy(f,{
          apply(target,receiver,xs) {
            assert.equal(callbacks.length,i,path);
            callbacks.push(target);
            assert.equal(receiver,undefined,path);
            if (replace) assert.deepEqual([...xs],["a",0,"a"],path);
            else {
              assert.equal(xs.length,2,path);
              for (const x of xs) assert.ok([1,2,3].includes(x),path);
            }
            try { Reflect.apply(target,receiver,xs); }
            catch (e) {
              assert.equal(Object.getPrototypeOf(e),exceptional,path);
              thrown = e;
              throw e;
            }
            assert.fail("Expected abrupt class entry");
          }
        });
        try { Reflect.apply(native,self,replace ? [args[0],observed] : [observed]); }
        catch (e) {
          assert.ok(thrown,path);
          assert.equal(e,thrown,path);
          if (replace) assert.equal(args[0].lastIndex,0,path);
          else assert.deepEqual([...self],[1,2,3],path);
          caught.push(e);
          throw e;
        }
        assert.fail("Expected propagated TypeError");
      }
    })});
  }
  hook(string,"replace",0);
  hook(array,"sort",1);
  return {
    finish() {
      finish();
      assert.deepEqual(attempted,[0,1],path);
      assert.deepEqual(methods,["replace","sort"],path);
      assert.equal(callbacks.length,2,path);
      assert.equal(new Set(caught).size,2,path);
    },
    restore() { for (const undo of restore.reverse()) undo(); }
  };
}

function run(row,source,harness,mode,probe) {
  const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
  for (const name of row.harness) {
    const code = harness.get(name);
    assert.equal(typeof code,"string",path);
    assert.equal(sha256(code),scripts.get(name),path);
    new Script(code,{filename:name}).runInContext(ctx,{timeout:1000});
  }
  const monitor = probe ? instrument(ctx) : undefined;
  try {
    const test = new Script((mode === "strict" ? '"use strict";\n' : "")+source,{filename:path});
    assert.equal(test.runInContext(ctx,{timeout:1000}),undefined,path);
    monitor?.finish();
  } finally { monitor?.restore(); }
}

export function observeSmClassCallback(selection,harness) {
  if (!selection.length) return 0;
  assert.equal(selection.length,1,path);
  const [{row,profile,source}] = selection;
  validateSmClassCallback(row,profile);
  assert.equal(sha256(source),digest,path);
  for (const mode of row.modes) {
    run(row,source,harness,mode,false);
    run(row,source,harness,mode,true);
  }
  return row.modes.length;
}
