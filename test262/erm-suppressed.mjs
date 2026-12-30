import assert from "node:assert/strict";
import { types } from "node:util";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";

import { observeErmThrown } from "./erm-abrupt.mjs";

export const ermSuppressedSite = path => cases.has(path);

const cases = new Map([
  ["test/staging/explicit-resource-management/await-using-mixed-throws-suppressed-error-from-sync-and-async-disposals.js",{"sha256":"8e016ca788b75334f7e2a2f123c6ab980e58d67ec4cb82866a6b1c07516efbe8","kind":"async","probes":3,"profile":"asyncErmSuppressed","delay":"once","message":"An error was suppressed during disposal","fields":["The Symbol.dispose is throwing!","The Symbol.asyncDispose is throwing!"]}],
  ["test/staging/explicit-resource-management/await-using-mixed-throws-suppressed-error.js",{"sha256":"fbb8d5d6b8ae1b9218242e5e16a9ea79226e499c38dba7b2e831bfad230755f1","kind":"sync","probes":3,"profile":"asyncErmSuppressed","delay":"now","message":"An error was suppressed during disposal","fields":["The Symbol.dispose is throwing!","The Symbol.asyncDispose is throwing!"]}],
  ["test/staging/explicit-resource-management/await-using-throws-suppressed-error-from-disposals.js",{"sha256":"dec025168a842bbbcd015f747d80fc5299a1451c9b5d9878b644751f22af224d","kind":"two","probes":3,"profile":"asyncErmSuppressed","delay":"now","message":"An error was suppressed during disposal","fields":["The first Symbol.asyncDispose is throwing!","The second Symbol.asyncDispose is throwing!"]}],
  ["test/staging/explicit-resource-management/await-using-throws-suppressed-error-from-try-and-disposal.js",{"sha256":"16c07a6c21dbe901b52894e349775eb6648fcffcf47c57c83d7f47f3faf94ed0","kind":"user","probes":3,"profile":"asyncErmSuppressed","delay":"now","message":"An error was suppressed during disposal","fields":["Symbol.asyncDispose is throwing!","User code is throwing!"]}],
  ["test/staging/explicit-resource-management/await-using-throws-suppressed-error-of-undefined.js",{"sha256":"7de053f1526f435e974b6cc3a291bc03af002c42a88756821fc2686896832399","kind":"undefined","probes":3,"profile":"asyncErmSuppressed","delay":"now","message":"An error was suppressed during disposal","fields":[]}],
]);
export function ermSuppressedMetadata(row,profile,source) {
  if (profile !== "asyncErmSuppressed") return null;
  const {path} = row;
  const spec = cases.get(path);
  assert.ok(spec,path);
  assert.equal(row.phase,"positive",path);
  assert.equal(row.type,null,path);
  assert.equal(row.sha256,spec.sha256,path);
  assert.equal(sha256(source),spec.sha256,path);
  assert.deepEqual(row.modes,["sloppy","strict"],path);
  assert.deepEqual(row.flags,["async"],path);
  assert.deepEqual(row.includes,["asyncHelpers.js"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js","doneprintHandle.js","asyncHelpers.js"],path);
  return spec;
}

// Only in the second disposable observation realm. Preserve the
// original inherited implementation and operand. Keep the identity of
// the second wrapper independently of the two SameValue comparisons.
const inspect = new Script(`
  (() => {
    const intrinsic = Function.prototype[Symbol.hasInstance];
    const apply = Reflect.apply;
    const values = [];
    Object.defineProperty(SuppressedError,Symbol.hasInstance,{
      configurable:true,
      value:function(value) {
        const passed = apply(intrinsic,this,[value]);
        values.push({value,receiver:this,passed});
        return passed;
      }
    });
    return values;
  })()
`,{filename:"inspect-erm-suppressed.js"});

export function monitorErmSuppressed(ctx,path) {
  const spec = cases.get(path);
  const seen = inspect.runInContext(ctx,{timeout:1000});
  return observeErmThrown(ctx,path,spec,(s,first,report) => {
    assert.equal(seen.length,1,report);
    const {value:second,receiver,passed} = seen[0];
    assert.equal(passed,true,report);
    assert.equal(receiver,s.suppressed,report);
    assert.equal(Object.getPrototypeOf(second),s.suppressed.prototype,report);
    assert.ok(types.isNativeError(second),report);
    assert.notEqual(first,second,report);
    assert.equal(s.instances.length,1,report);
    assert.deepEqual([...s.instances[0]],[true,"error is an instanceof SuppressedError"],report);
    assert.equal(s.checks.length,2,report);
    const absent = spec.kind === "undefined";
    if (!absent) assert.notEqual(first.error,first.suppressed,report);
    for (const [i,key] of ["error","suppressed"].entries()) {
      for (const obj of [first,second]) {
        const d = Object.getOwnPropertyDescriptor(obj,key);
        assert.ok(d && Object.hasOwn(d,"value"),report);
        assert.equal(d.writable,true,report);
        assert.equal(d.enumerable,false,report);
        assert.equal(d.configurable,true,report);
        assert.equal(d.value,first[key],report);
        if (absent) assert.equal(d.value,undefined,report);
        else {
          assert.equal(Object.getPrototypeOf(d.value),s.testError.prototype,report);
          assert.equal(d.value.message,spec.fields[i],report);
        }
      }
      const args = s.checks[i];
      assert.equal(args.length,3,report);
      assert.equal(args[0],second[key],report);
      assert.equal(args[1],first[key],report);
      assert.equal(args[2],"error."+key,report);
    }
  });
}
