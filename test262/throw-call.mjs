import { Script } from "node:vm";
import assert from "node:assert/strict";
import { bindings, counters, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/throw/S12.13_A3_T6.js",{"sha256":"75f46c8d546cbce8eb0360b2dd787e82debf9553376df4fe4b62b28baf421e72","kind":"calls"}],
]);


export const observer = makeObserver(cases,(ctx,row,mode,spec,source)=>{
  const {path}=row;
  const funcs=["adding1","adding2","adding3","adding4"],names=["i","e",...funcs];
  for (const name of names) assert.equal(name in ctx,false,path);
  const passed=noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    passed();
    const bound=new Map([["i",1]]);
    for (const name of funcs) {
      assert.equal(typeof ctx[name],"function",path);
      assert.equal(ctx[name].name,name,path);
      assert.equal(ctx[name].length,name==="adding4"?1:0,path);
      bound.set(name,ctx[name]);
    }
    bindings(ctx,path,names,bound);
    instrument(row,mode,spec,source,other=>{
      const read=value=>["get","i",value],write=value=>["set","i",value];
      const step=[write(0),read(0),write(1)];
      const complete=counters(other,path,["i"],[
        ...step,
        ...step,read(1),read(1),
        ...step,read(1),
        // No global activity for adding4(1). Supplemental calls follow.
        read(1),write(2),read(2),write(3),read(3),read(3),write(4),read(4),
      ]);
      return answer=>{
        assert.equal(answer,undefined,path);
        for(const [expression,want] of [["adding1()",1],["adding2()",3],
          ["adding3()",undefined],["adding4(7)",8],["i",4]]) {
          assert.equal(new Script(expression).runInContext(other,{timeout:1000}),want,path);
        }
        complete();
      };
    });
  };
});
