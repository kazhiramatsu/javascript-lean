import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/variable/S12.2_A11.js",{"sha256":"4262882889e326b89a519a7faa727e37a732743a80976c42ece36e96c94c0d5f","kind":"alias","name":"__declared__var","value":"baloon"}],
  ["test/language/statements/variable/S12.2_A4.js",{"sha256":"e529059a1cc6832642e0d676c1d1991421ed7402512d50eb58ac5052f4ce2a7f","kind":"numeric","name":"__var","value":1}],
  ["test/language/statements/variable/S12.2_A9.js",{"sha256":"676527aa9ccd5e13a5a4182f7de6a14a9ff09ae4827fa70ea73b98fb3c3ba5a8","kind":"loop","name":"__declared__var","value":null}],
  ["test/language/statements/variable/S12.2_A2.js",{"sha256":"f275c0a70678db1f36cc54fd84b821a8af119b049f261269757687bdd1ee79cf","kind":"deletion","name":"__variable","value":"defined"}],
]);

function monitor(ctx,row,mode,spec,source) {
  const { path } = row;
  const { name, kind, value } = spec;
  const loop = kind === "loop";
  const names = loop ? ["enumed","__prop",name] : [name];
  const clean = noFailure(ctx,path);
  for (const target of names) assert.equal(target in ctx,false,path);
  return result => {
    assert.equal(result,undefined,path);
    clean();
    const expected = loop
      ? new Map([["enumed",true],["__prop",name],[name,undefined]])
      : new Map([[name,value]]);
    bindings(ctx,path,names,expected);
    if (kind === "deletion") {
      assert.equal(mode,"sloppy",path);
      return;
    }
    if (loop) {
      const visible = Object.keys(ctx);
      assert.equal(visible.filter(k => k === name).length,1,path);
      assert.deepEqual(visible.slice(-3),names,path);
    }
    instrument(row,mode,spec,source,other => {
      const events = [];
      const slots = loop ? ["enumed","__prop"] : [name];
      if (loop) {
        const earlier = Object.keys(other);
        for (const k of [...earlier,...names]) {
          events.push(["set","__prop",k],["get","__prop",k]);
          if (k === name) events.push(["set","enumed",true]);
        }
        events.push(["get","enumed",true]);
      } else if (kind === "alias") {
        events.push(["set",name,value],["get",name,value],["get",name,value]);
      } else {
        assert.equal(kind,"numeric",path);
        events.push(["get",name,undefined],["set",name,undefined],
          ["set",name,value],["get",name,value]);
      }
      const done = counters(other,path,slots,events);
      return result => {
        assert.equal(result,undefined,path);
        done();
      };
    });
  };
}

export const variableGlobal = makeObserver(
  new Map([...cases].filter(([,spec]) => spec.kind !== "deletion")),monitor);
export const variableGlobalSloppy = makeObserver(
  new Map([...cases].filter(([,spec]) => spec.kind === "deletion")),monitor);
