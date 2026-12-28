import assert from "node:assert/strict";
import { bindings, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/try/S12.14_A14.js",{"sha256":"1ec0a4c2c01f095dc2737e360f0a22ef2b3376946b8bae14f30c899d75f456d4","kind":"protected"}],
]);


const keys=["p1","p2","p3","value","valueOf","parseInt","NaN","Infinity","eval",
  "parseFloat","isNaN","isFinite"];

function check(obj,path,initial) {
  assert.deepEqual(Reflect.ownKeys(obj),keys,path);
  const data={p1:initial?"a":"pass",p2:initial?"b":"pass",p3:"c",
    value:"myObj_value",NaN:"obj_NaN",Infinity:"obj_Infinity"};
  const functions=new Set();
  for (const name of keys) {
    const d=Object.getOwnPropertyDescriptor(obj,name);
    assert.ok(d.writable&&d.enumerable&&d.configurable,path);
    if(Object.hasOwn(data,name)) assert.equal(d.value,data[name],path);
    else {
      assert.equal(typeof d.value,"function",path);
      assert.equal(d.value.name,name,path);
      assert.equal(d.value.length,0,path);
      functions.add(d.value);
    }
  }
  assert.equal(functions.size,6,path);
}

function observeWrites(row,mode,spec,source) {
  const {path}=row;
  instrument(row,mode,spec,source,ctx=>{
    const events=[];
    let ref;
    Object.defineProperty(ctx,"myObj",{
      enumerable:true,configurable:true,
      get(){return ref;},
      set(obj){
        assert.equal(ref,undefined,path);
        check(obj,path,true);
        ref=new Proxy(obj,{
          get(t,k,receiver){
            assert.equal(receiver,ref,path);
            const v=Reflect.get(t,k,receiver);
            if(k===Symbol.unscopables) {
              assert.equal(v,undefined,path);
              events.push(["visible"]);
            } else events.push(["get",k,v]);
            return v;
          },
          set(t,k,v,receiver){
            assert.equal(receiver,ref,path);
            events.push(["set",k,v]);
            return Reflect.set(t,k,v,receiver);
          }
        });
      }
    });
    return completion=>{
      assert.equal(completion,undefined,path);
      assert.deepEqual(events,[
        ["visible"],["get","p1","a"],["visible"],["set","p1","pass"],["get","p1","pass"],
        ["visible"],["set","p1","fail"],["visible"],["get","p2","b"],
        ["visible"],["set","p1","pass"],["visible"],["set","p2","pass"],
        ["get","p1","pass"],["get","p2","pass"],["set","p1","fail"],
        ["visible"],["get","p3","c"],["visible"],["set","p1","pass"],["get","p1","pass"],
      ],path);
    };
  });
}

export const observer=makeObserver(cases,(ctx,row,mode,spec,source)=>{
  const {path}=row,names=["myObj","e","p1","p2","p3"];
  assert.equal(mode,"sloppy",path);
  for (const name of names) assert.equal(name in ctx,false,path);
  const passed=noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    passed();
    bindings(ctx,path,names,new Map([["myObj",ctx.myObj]]));
    check(ctx.myObj,path,false);
    observeWrites(row,mode,spec,source);
  };
});
