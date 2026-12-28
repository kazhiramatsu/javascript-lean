import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";

// For completed Script profiles whose catches never mask a failing
// comparison. The ordered list contains only externally visible calls.
export function sameChecks(ctx,path,expected) {
  let seen = 0;
  ctx.assert.sameValue = new Proxy(ctx.assert.sameValue,{
    apply(fn,receiver,args) {
      assert.ok(seen < expected.length,path);
      const row = expected[seen++];
      assert.equal(args.length,row.length,path);
      for (let i=0;i<args.length;i++) assert.equal(args[i],row[i],path);
      const output = Reflect.apply(fn,receiver,args);
      assert.equal(output,undefined,path);
      return output;
    }
  });
  return () => assert.equal(seen,expected.length,path);
}

export function noFailure(ctx,path) {
  let failures = 0;
  ctx.Test262Error = new Proxy(ctx.Test262Error,{
    construct(fn,args,target) {
      failures++;
      return Reflect.construct(fn,args,target);
    }
  });
  return () => assert.equal(failures,0,path);
}

export function bindings(ctx,path,all,expected) {
  for (const name of all) {
    const d = Object.getOwnPropertyDescriptor(ctx,name);
    assert.equal(Boolean(d),expected.has(name),path);
    if (d) {
      assert.equal(d.writable,true,path);
      assert.equal(d.enumerable,true,path);
      assert.equal(d.configurable,false,path);
      assert.equal(d.value,expected.get(name),path);
    }
  }
}

export function counters(ctx,path,slots,events) {
  let seen = 0;
  function expect(kind,name) {
    assert.ok(seen < events.length,path);
    const [op,key,value] = events[seen++];
    assert.equal(kind,op,path);
    assert.equal(name,key,path);
    return value;
  }
  for (const slot of slots) {
    let current;
    Object.defineProperty(ctx,slot,{
      enumerable:true,configurable:true,
      get() {
        assert.equal(current,expect("get",slot),path);
        return current;
      },
      set(x) {
        assert.equal(x,expect("set",slot),path);
        current = x;
      }
    });
  }
  return () => assert.equal(seen,events.length,path);
}

export function instrument(row,mode,spec,source,setup) {
  const { path } = row;
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  const ctx = scriptContext({ codeGeneration:{ strings:false,wasm:false } });
  new Script(`
    class Test262Error extends Error {}
    const assert = { sameValue(a,b) { if (!Object.is(a,b)) throw new Test262Error(); } };
  `).runInContext(ctx,{ timeout:1000 });
  const check = setup(ctx);
  const code = (mode === "strict" ? '"use strict";\n' : "") + source;
  const output = new Script(code,{ filename:path }).runInContext(ctx,{ timeout:1000 });
  check(output);
}

export function makeObserver(cases,install) {
  return {
    paths: [...cases.keys()],
    get: path => cases.get(path),
    monitor(ctx,row,mode,spec,source) {
      const { path } = row;
      assert.ok(cases.has(path),path);
      assert.equal(cases.get(path),spec,path);
      assert.equal(row.sha256,spec.sha256,path);
      assert.equal(sha256(source),spec.sha256,path);
      assert.ok(mode === "sloppy" || mode === "strict",path);
      assert.ok(row.modes.includes(mode),path);
      return install(ctx,row,mode,spec,source);
    }
  };
}
