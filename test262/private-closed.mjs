// The proposal changes the first nonextensible instance. In ECMA-262
// (2025), an ordinary object's extensibility flag only guards public
// property creation. Stop at the first failing assert.throws.
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { scriptContext } from "./realm.mjs";
import { sha256 } from "./inventory.mjs";

const root = "test/language/statements/class/";
const readers = new Map([
  [root + "elements/private-class-field-on-nonextensible-objects.js",
    new Script("obj => obj.val()")],
  [root + "subclass/private-class-field-on-nonextensible-return-override.js",
    new Script("obj => ClassWithPrivateField.val(obj)")],
]);

export const closedProfile = "classPrivateClosedStrict";
export const closedMessage = "Expected a TypeError to be thrown but no exception was thrown at all";

export function validateClosed(row) {
  const { path } = row;
  assert.ok(readers.has(path),path);
  assert.deepEqual([row.phase,row.type,row.flags,row.modes,row.includes],
    ["positive",null,["onlyStrict"],["strict"],[]],path);
  assert.deepEqual(row.features,
    ["class","class-fields-private","class-fields-public","nonextensible-applies-to-private"],path);
  assert.deepEqual(row.harness,["assert.js","sta.js"],path);
}

function instrument(ctx,path) {
  const events = [];
  let receiver;
  const trace = (owner,key) => {
    const fn = owner[key];
    owner[key] = new Proxy(fn,{
      apply(f,self,args) {
        events.push(key);
        if (key === "sameValue") {
          assert.equal(args[0],42,path);
          assert.equal(args[1],42,path);
        }
        if (key === "throws") {
          assert.equal(args[0],ctx.TypeError,path);
          assert.equal(typeof args[1],"function",path);
        }
        const result = Reflect.apply(f,self,args);
        if (key === "preventExtensions") {
          assert.equal(result,args[0],path);
          receiver = result;
          assert.equal(Object.isExtensible(receiver),false,path);
        }
        return result;
      },
    });
  };
  trace(ctx.Object,"preventExtensions");
  trace(ctx.assert,"sameValue");
  trace(ctx.assert,"throws");
  return () => {
    assert.deepEqual(events,["sameValue","throws","preventExtensions"],path);
    assert.equal(Object.isExtensible(receiver),false,path);
    assert.deepEqual(Reflect.ownKeys(receiver),[],path);
    const read = readers.get(path).runInContext(ctx,{timeout:1000});
    assert.equal(read(receiver),42,path);
  };
}

export function observeClosed(selection,harness) {
  for (const { profile,row,source } of selection) {
    validateClosed(row);
    assert.equal(profile,closedProfile,row.path);
    assert.equal(sha256(source),row.sha256,row.path);
    const script = new Script('"use strict";\n' + source,{filename:row.path});
    // Compare an untouched run with an independent run that records
    // the closed receiver and reads through its class's own method.
    for (const trace of [false,true]) {
      const ctx = scriptContext({codeGeneration:{strings:false,wasm:false}});
      for (const file of row.harness) {
        const code = harness.get(file);
        assert.equal(typeof code,"string",file);
        new Script(code,{filename:file}).runInContext(ctx,{timeout:1000});
      }
      const finish = trace ? instrument(ctx,row.path) : null;
      assert.throws(() => script.runInContext(ctx,{timeout:1000}),
        e => e?.constructor === ctx.Test262Error && e.message === closedMessage,row.path);
      finish?.();
    }
  }
  return selection.length;
}
