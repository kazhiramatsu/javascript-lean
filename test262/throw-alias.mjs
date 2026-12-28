import assert from "node:assert/strict";
import { bindings, instrument, makeObserver, noFailure } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/statements/throw/S12.13_A2_T6.js",{"sha256":"277ec222c9d4841273c672a0bb60a2f90a73749d2847d387741e4e63f4151d8c","kind":"keep"}],
  ["test/language/statements/try/S12.14_A18_T6.js",{"sha256":"6a72484c5ceef7fca64de6fe645b6109579cfc72f871c0cd3f2ab95961dd8966","kind":"mutate"}],
]);

const order=["p1","p2","p3","value","valueOf","parseInt","NaN","Infinity","eval",
  "parseFloat","isNaN","isFinite","i"];

function descriptors(obj,path,last) {
  assert.deepEqual(Reflect.ownKeys(obj),order,path);
  const fields={p1:"a",p2:"b",p3:"c",value:"myObj_value",NaN:"obj_NaN",Infinity:"obj_Infinity",i:last};
  const functions=new Set();
  for (const name of order) {
    const d=Object.getOwnPropertyDescriptor(obj,name);
    assert.ok(d.writable && d.configurable && d.enumerable,path);
    if (Object.hasOwn(fields,name)) assert.equal(d.value,fields[name],path);
    else {
      assert.equal(typeof d.value,"function",path);
      assert.equal(d.value.name,name,path);
      assert.equal(d.value.length,0,path);
      functions.add(d.value);
    }
  }
  assert.equal(functions.size,6,path);
}

function effects(row,mode,spec,source) {
  const { path }=row;
  instrument(row,mode,spec,source,other => {
    let ref;
    const events=[];
    Object.defineProperty(other,"myObj",{
      enumerable:true,configurable:true,
      get() { return ref; },
      set(obj) {
        assert.equal(ref,undefined,path);
        descriptors(obj,path,7);
        ref=new Proxy(obj,{
          get(t,key,receiver) {
            assert.equal(receiver,ref,path);
            const x=Reflect.get(t,key,receiver);
            events.push(["read",key]);
            if (key !== "eval") return x;
            return new Proxy(x,{
              apply(fn,that,args) {
                assert.equal(that,ref,path);
                assert.equal(args.length,0,path);
                const value=Reflect.apply(fn,that,args);
                events.push(["call",key,value]);
                return value;
              }
            });
          },
          set(t,key,x,receiver) {
            assert.equal(receiver,ref,path);
            events.push(["write",key,x]);
            return Reflect.set(t,key,x,receiver);
          }
        });
      }
    });
    return value => {
      assert.equal(value,undefined,path);
      const want=[["read","p1"],["read","value"],["read","eval"],["call","eval","obj_eval"],
        ["write","i",6],["read","i"]];
      if (spec.kind === "mutate") want.push(["write","i",6],["write","i",10],["read","i"]);
      assert.deepEqual(events,want,path);
    };
  });
}

export const observer = makeObserver(cases,(ctx,row,mode,spec,source) => {
  const { path } = row;
  for (const name of ["myObj","e"]) assert.equal(name in ctx,false,path);
  const passed=noFailure(ctx,path);
  return value => {
    assert.equal(value,undefined,path);
    passed();
    bindings(ctx,path,["myObj","e"],new Map([["myObj",ctx.myObj]]));
    descriptors(ctx.myObj,path,spec.kind === "mutate" ? 10 : 6);
    effects(row,mode,spec,source);
  };
});
