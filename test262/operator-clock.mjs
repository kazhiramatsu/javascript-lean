import assert from "node:assert/strict";
import { makeObserver, bindings, noFailure, instrument } from "./try-flow.mjs";

const cases = new Map([
  ["test/language/expressions/addition/S11.6.1_A2.2_T2.js",{"sha256":"25bec63788238d8f06c6eb47a046dd24281bc82eacface22f577aea287b69fc7","kind":"epoch","probes":4,"profile":"operatorClock"}],
]);

function checkDate(ctx,path,date) {
  assert.equal(Object.getPrototypeOf(date),ctx.Date.prototype,path);
  assert.equal(Reflect.apply(ctx.Date.prototype.getTime,date,[]),0,path);
  assert.equal(Reflect.ownKeys(date).length,0,path);
}

function record(row,mode,spec,source) {
  const {path} = row;
  const restore = [];
  try {
    instrument(row,mode,spec,source,ctx=>{
      const dateProto = ctx.Date.prototype;
      const objectProto = ctx.Object.prototype;
      const log = [];
      const times = new Map();
      let current;
      let box;
      const replace = (o,name,traps) => {
        const d = Object.getOwnPropertyDescriptor(o,name);
        assert.equal(typeof d.value,"function",path);
        const proxy = new Proxy(d.value,traps);
        Object.defineProperty(o,name,{...d,value:proxy});
        restore.push(()=>Object.defineProperty(o,name,d));
        return proxy;
      };
      const makeDate = replace(ctx,"Date",{
        apply(){assert.fail(path);},
        construct(fn,args,target) {
          assert.equal(target,makeDate,path);
          assert.equal(args.length,1,path);
          assert.equal(args[0],0,path);
          current = Reflect.construct(fn,args,fn);
          checkDate(ctx,path,current);
          assert.ok(!times.has(current),path);
          times.set(current,[]);
          log.push("date");
          return current;
        }
      });
      const makeObject = replace(ctx,"Object",{
        apply(){assert.fail(path);},
        construct(fn,args,target) {
          assert.equal(target,makeObject,path);
          assert.equal(args.length,0,path);
          assert.equal(box,undefined,path);
          box = Reflect.construct(fn,args,fn);
          assert.equal(Object.getPrototypeOf(box),objectProto,path);
          assert.equal(Reflect.ownKeys(box).length,0,path);
          log.push("object");
          return box;
        }
      });
      replace(dateProto,Symbol.toPrimitive,{
        apply(fn,self,args) {
          assert.equal(self,current,path);
          assert.equal(ctx.date,current,path);
          assert.equal(args.length,1,path);
          assert.equal(args[0],"default",path);
          const before = times.get(self).length;
          log.push("hint");
          const result = Reflect.apply(fn,self,args);
          assert.equal(times.get(self).length,before+1,path);
          assert.equal(result,times.get(self)[before],path);
          return result;
        }
      });
      replace(dateProto,"valueOf",{apply(){assert.fail(path);}});
      replace(dateProto,"toString",{
        apply(fn,self,args) {
          assert.equal(self,current,path);
          assert.equal(ctx.date,current,path);
          assert.equal(args.length,0,path);
          log.push("display");
          const value = Reflect.apply(fn,self,args);
          assert.equal(typeof value,"string",path);
          const seen = times.get(self);
          if (seen.length) assert.equal(value,seen[0],path);
          seen.push(value);
          return value;
        }
      });
      for (const name of ["valueOf","toString"]) replace(objectProto,name,{
        apply(fn,self,args) {
          const out = Reflect.apply(fn,self,args);
          if (self === box && box !== undefined) {
            assert.equal(args.length,0,path);
            assert.equal(out,name === "valueOf" ? box : "[object Object]",path);
            log.push(name);
          }
          return out;
        }
      });
      return result=>{
        assert.equal(result,undefined,path);
        assert.equal(times.size,spec.probes,path);
        assert.equal(ctx.date,current,path);
        assert.deepEqual(Array.from(times.values(),seen=>seen.length),[4,2,2,2],path);
        assert.deepEqual(log,[
          "date","hint","display","hint","display","display","display",
          "date","hint","display","display",
          "date","hint","display","display",
          "date","object","hint","display","valueOf","toString","display"
        ],path);
      };
    });
  } finally {
    for (const undo of restore.reverse()) undo();
  }
}

function monitor(ctx,row,mode,spec,source) {
  const {path} = row;
  assert.equal("date" in ctx,false,path);
  const clean = noFailure(ctx,path);
  return result=>{
    assert.equal(result,undefined,path);
    clean();
    checkDate(ctx,path,ctx.date);
    bindings(ctx,path,["date"],new Map([["date",ctx.date]]));
    record(row,mode,spec,source);
  };
}

export const operatorClock = makeObserver(cases,monitor);
