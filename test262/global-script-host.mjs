import assert from "node:assert/strict";
import { Script } from "node:vm";

// Install only after the caller has authenticated the Script and every helper.
// Inputs are fixed here by each profile, never compiled from the caller's text.
export function nestedScripts(ctx,path,steps) {
  assert.equal("$262" in ctx,false,path);
  if (steps.length === 0) return () => assert.equal("$262" in ctx,false,path);
  const host = Object.create(null);
  const scripts = steps.map(({text},i) => new Script(text,{filename:path+"#script-"+i}));
  let count = 0, finished = 0;
  const errors = new Set();
  const invoke = {
    evalScript(text) {
      assert.equal(this,host,path);
      assert.equal(arguments.length,1,path);
      const i = count++;
      assert.equal(i,finished,path);
      assert.ok(i < steps.length,path);
      const step = steps[i];
      assert.equal(text,step.text,path);
      step.before?.();
      let result;
      try {
        result = scripts[i].runInContext(ctx,{timeout:1000});
      } catch (error) {
        if (!step.failure) throw error;
        assert.equal(Object.getPrototypeOf(error),step.failure.prototype,path);
        assert.equal(errors.has(error),false,path);
        errors.add(error);
        step.after?.(error);
        finished++;
        throw error;
      }
      assert.equal(step.failure,undefined,path);
      assert.equal(result,undefined,path);
      step.after?.(result);
      finished++;
      return result;
    }
  }.evalScript;
  Object.setPrototypeOf(invoke,null);
  Object.defineProperty(host,"evalScript",{value:Object.freeze(invoke)});
  Object.defineProperty(ctx,"$262",{value:Object.freeze(host)});
  return () => {
    assert.equal(count,steps.length,path);
    assert.equal(finished,count,path);
    assert.equal(errors.size,steps.filter(step=>step.failure).length,path);
    assert.equal(ctx.$262,host,path);
  };
}
