import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/labeled/S12.12_A1_T1.js",{"sha256":"5dd8b8dfc30d67097ccfffecda8112edf620ab8d382caefe41a068d9fe303ef2","probes":0}],
]);

function fields(object,path) {
  const names = Reflect.ownKeys(object);
  assert.equal(names.length,2,path);
  for (const [i,k] of ["p1","p2"].entries()) {
    assert.equal(names[i],k,path);
    const d = Object.getOwnPropertyDescriptor(object,k);
    assert.equal(d.value,1,path);
    assert.equal(d.writable,true,path);
    assert.equal(d.enumerable,true,path);
    assert.equal(d.configurable,true,path);
  }
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const {path} = row;
  const clean = noFailure(ctx,path);
  return output => {
    assert.equal(output,undefined,path);
    clean();
    fields(ctx.object,path);
    bindings(ctx,path,["object","i","result","lbl"],
      new Map([["object",ctx.object],["i","p1"],["result",1]]));
    // Equal numeric payloads cannot by themselves detect the wrong key.
    // A second context records reads of the still-enumerable properties.
    instrument(row,mode,spec,source,other => {
      let holder;
      const keys = [];
      Object.defineProperty(other,"object",{
        configurable:true,enumerable:true,
        get(){ return holder; },
        set(x) {
          assert.equal(holder,undefined,path);
          holder = x;
          fields(holder,path);
          for (const k of ["p1","p2"]) {
            const value = holder[k];
            Object.defineProperty(holder,k,{enumerable:true,configurable:true,
              get(){ keys.push(k); return value; }
            });
          }
        }
      });
      const end = counters(other,path,["result","i"],[
        ["set","result",0],["set","i","p1"],["get","result",0],
        ["get","i","p1"],["set","result",1],["get","result",1]
      ]);
      return value => {
        assert.equal(value,undefined,path);
        end();
        assert.equal(keys.length,1,path);
        assert.equal(keys[0],"p1",path);
      };
    });
  };
});
