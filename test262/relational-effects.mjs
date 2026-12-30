import assert from "node:assert/strict";
import { makeObserver, sameChecks, bindings, instrument } from "./try-flow.mjs";
import { expectData } from "./annex-eval-common.mjs";

const cases = new Map([
  ["test/language/expressions/greater-than/11.8.2-1.js",{"sha256":"f122c537dbb5aeaa479590cb786b72ad4ddc3213b88639f42323ec1e1fd69ba3","kind":"greater","probes":2,"profile":"relationalEffects","left":"valueOf","right":"valueOf","x":3,"y":4}],
  ["test/language/expressions/greater-than/11.8.2-2.js",{"sha256":"9d60cdbff0dd9f272ecb81b9db2c05ffff4545bd62ab3893875dc34930d74a9f","kind":"greater","probes":2,"profile":"relationalEffects","left":"valueOf","right":"toString","x":3,"y":4}],
  ["test/language/expressions/greater-than/11.8.2-3.js",{"sha256":"6d265af30f091a1eb0863ddb65e745fb4a1fbc464cbf805ac229720501280f7a","kind":"greater","probes":2,"profile":"relationalEffects","left":"toString","right":"valueOf","x":3,"y":4}],
  ["test/language/expressions/greater-than/11.8.2-4.js",{"sha256":"edc79121a134728288fd13fbbbafdf29611a0598c191cc3b8d1971fa791f9de5","kind":"greater","probes":2,"profile":"relationalEffects","left":"toString","right":"toString","x":3,"y":4}],
  ["test/language/expressions/less-than-or-equal/11.8.3-1.js",{"sha256":"f2a457380f6fea8464a6d69fab5a9c5806dab0bf3779442d90a271b3c6daa9c0","kind":"lessOrEqual","probes":2,"profile":"relationalEffects","left":"valueOf","right":"valueOf","x":4,"y":2}],
  ["test/language/expressions/less-than-or-equal/11.8.3-2.js",{"sha256":"7c0135033b2c9286d4a0a3a0d502fd59372163249fe684e0bfb3b82be4be8bf8","kind":"lessOrEqual","probes":2,"profile":"relationalEffects","left":"valueOf","right":"toString","x":4,"y":2}],
  ["test/language/expressions/less-than-or-equal/11.8.3-3.js",{"sha256":"5524e57987661cb70418d6bc551ed905b2c9b2fceec1fe62164b2954031125c9","kind":"lessOrEqual","probes":2,"profile":"relationalEffects","left":"toString","right":"valueOf","x":4,"y":2}],
  ["test/language/expressions/less-than-or-equal/11.8.3-4.js",{"sha256":"a8313c1e7427525380ecc24ac204a9288cb09548bca489f33b06d85a57b3cd13","kind":"lessOrEqual","probes":2,"profile":"relationalEffects","left":"toString","right":"toString","x":4,"y":2}],
  ["test/language/expressions/relational/S9.1_A1_T4.js",{"sha256":"89427f1aa0a8d99bfd99d0fe2130fa31cc6f2275b7500aae844742defaa15498","kind":"mixed","probes":2,"profile":"relationalEffects"}],
]);

function checkMethod(ctx,path,o,fields) {
  assert.equal(Object.getPrototypeOf(o),ctx.Object.prototype,path);
  assert.deepEqual(Reflect.ownKeys(o),fields,path);
  for (const name of fields) {
    const f = o[name];
    assert.equal(typeof f,"function",path);
    assert.equal(Object.getPrototypeOf(f),ctx.Function.prototype,path);
    expectData(path,o,name,f,true,true,true);
    expectData(path,f,"length",0,false,false,true);
    expectData(path,f,"name",name,false,false,true);
  }
}

function trace(ctx,spec,path) {
  const mixed = spec.kind === "mixed";
  const fields = mixed ? [["valueOf","toString"],["valueOf","toString"]] :
    [[spec.left],[spec.right]];
  const events = [], receivers = [];
  const originals = [];
  const root = ctx.Object.prototype;
  const inherited = Object.getOwnPropertyDescriptor(root,"valueOf");
  const wrap = (f,field,slot) => new Proxy(f,{
    apply(fn,self,args) {
      const i = receivers.indexOf(self);
      if (i === -1 && slot === null) return Reflect.apply(fn,self,args);
      if (slot !== null) assert.equal(i,slot,path);
      assert.equal(args.length,0,path);
      events.push(["call",i,field]);
      const result = Reflect.apply(fn,self,args);
      if (slot === null) assert.equal(result,self,path);
      else events.push(["return",i,result]);
      return result;
    }
  });
  Object.defineProperty(root,"valueOf",{...inherited,value:wrap(inherited.value,"inherited",null)});
  const names = mixed ? ["object"] : ["obj1","obj2"];
  for (const name of names) {
    let current;
    Object.defineProperty(ctx,name,{
      configurable:true,enumerable:true,
      set(o) {
        assert.ok(receivers.length < fields.length,path);
        assert.ok(!receivers.includes(o),path);
        const i = receivers.length;
        assert.equal(name,mixed ? "object" : names[i],path);
        checkMethod(ctx,path,o,fields[i]);
        receivers.push(o);
        events.push(["install",i]);
        for (const field of fields[i]) {
          const d = Object.getOwnPropertyDescriptor(o,field);
          originals.push([o,field,d]);
          Object.defineProperty(o,field,{...d,value:wrap(d.value,field,i)});
        }
        current = o;
      },
      get() {
        events.push(["read",receivers.indexOf(current)]);
        return current;
      }
    });
  }
  if (!mixed) {
    let state;
    Object.defineProperty(ctx,"accessed",{
      enumerable:true,configurable:true,
      set(x) { events.push(["accessed",x]); state=x; },
      get() { events.push(["seen",state]); return state; }
    });
  }
  return output => {
    try {
      assert.equal(output,undefined,path);
      assert.equal(receivers.length,2,path);
      if (mixed) {
        assert.deepEqual(events,[
          ["install",0],["read",0],["call",0,"valueOf"],["return",0,-2],
          ["install",1],["read",1],["call",1,"valueOf"],["return",1,"-2"]
        ],path);
      } else {
        const expected = [["accessed",false],["install",0],["install",1],["read",0],["read",1]];
        for (const [i,name,value] of [[0,spec.left,spec.x],[1,spec.right,spec.y]]) {
          if (name === "toString") expected.push(["call",i,"inherited"]);
          expected.push(["call",i,name]);
          if (i === 0) expected.push(["accessed",true]);
          expected.push(["return",i,value]);
        }
        expected.push(["seen",true]);
        assert.deepEqual(events,expected,path);
      }
    } finally {
      Object.defineProperty(root,"valueOf",inherited);
      for (const [o,key,d] of originals) Object.defineProperty(o,key,d);
    }
  };
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  const mixed = spec.kind === "mixed";
  const globals = ["obj1","obj2","object","accessed"];
  for (const name of globals) assert.ok(!Object.hasOwn(ctx,name),path);
  const expected = mixed ? [] : [
    [false,false,"The result of (obj1 " + (spec.kind === "greater" ? ">" : "<=") + " obj2) is false"],
    [true,true,"The value of accessed is true"]
  ];
  const complete = sameChecks(ctx,path,expected);
  return result => {
    assert.equal(result,undefined,path);
    complete();
    if (mixed) {
      bindings(ctx,path,globals,new Map([["object",ctx.object]]));
      checkMethod(ctx,path,ctx.object,["valueOf","toString"]);
    } else {
      bindings(ctx,path,globals,new Map([["obj1",ctx.obj1],["obj2",ctx.obj2],["accessed",true]]));
      assert.notEqual(ctx.obj1,ctx.obj2,path);
      checkMethod(ctx,path,ctx.obj1,[spec.left]);
      checkMethod(ctx,path,ctx.obj2,[spec.right]);
    }
    instrument(row,mode,spec,source,other=>trace(other,spec,path));
  };
}

export const relationalEffects = makeObserver(cases,monitor);
