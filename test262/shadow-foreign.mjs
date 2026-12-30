import assert from "node:assert/strict";
import { scriptContext } from "./realm.mjs";

// Install only for a path whose authenticated complete body requires
// exactly one foreign global. The host never enters that realm's code.
export function otherGlobal(ctx) {
  const global = scriptContext({codeGeneration:{strings:false,wasm:false}});
  assert.equal(typeof global.ShadowRealm,"function");
  for (const k of ["ShadowRealm","TypeError","SyntaxError","Function"])
    assert.notEqual(global[k],ctx[k]);
  let calls = 0;
  const host = Object.freeze({
    createRealm(...args) {
      assert.equal(args.length,0);
      assert.equal(++calls,1);
      return Object.freeze({global});
    },
  });
  Object.defineProperty(ctx,"$262",{value:host});
  return {global,done:() => assert.equal(calls,1)};
}
