import assert from "node:assert/strict";
import {hookNumberUnit} from "./intl-number-unit.mjs";

const files=new Map([
  ["test/intl402/Date/prototype/this-value-invalid-date.js","074ad0e297ac21910d134f305236fded4c54fc800b924100826082b0ad50a147"],
  ["test/intl402/Date/prototype/this-value-non-date.js","ea7e3d537251bb05d2dfc6e4ba5840c9cba0a5397b147b2de9634fe740599f7f"]
]);
export const intlDateReceiverSite=path=>files.has(path);
export function intlDateReceiverMetadata(row,profile) {
  const {path}=row;
  assert.ok(files.has(path),path);
  assert.equal(row.sha256,files.get(path),path);
  assert.equal(profile,"intlDateReceiver",path);
  assert.deepEqual([row.phase,row.type,row.flags,row.features,row.includes,row.harness,row.modes],
    ["positive",null,[],[],[],["assert.js","sta.js"],["sloppy","strict"]],path);
}

export const dateMethods=Object.freeze(["toLocaleString","toLocaleDateString","toLocaleTimeString"]);

export function observeDateTable(undo,ctx,path,begin) {
  let labels;
  hookNumberUnit(undo,ctx.Object,"getOwnPropertyNames",{
    apply(fn,self,args) {
      assert.equal(labels,undefined,path);
      assert.equal(self,ctx.Object,path);
      assert.equal(args.length,1,path);
      assert.equal(args[0],ctx.functions,path);
      const table=args[0];
      assert.equal(Object.getPrototypeOf(table),ctx.Object.prototype,path);
      assert.deepEqual(Reflect.ownKeys(table),dateMethods,path);
      for(const name of dateMethods) {
        const d=Object.getOwnPropertyDescriptor(table,name);
        assert.equal(d.value,ctx.Date.prototype[name],path);
        assert.ok(d.writable&&d.enumerable&&d.configurable,path);
      }
      labels=Reflect.apply(fn,self,args);
      assert.equal(Object.getPrototypeOf(labels),ctx.Array.prototype,path);
      assert.deepEqual(Array.from(labels),dateMethods,path);
      begin();
      return labels;
    }
  },path);
  return ()=>{
    assert.ok(labels,path);
    assert.deepEqual(Array.from(labels),dateMethods,path);
  };
}

export function traceIntlDateReceiver(ctx,script,path) {
  assert.ok(files.has(path),path);
  const invalid=path.endsWith("/this-value-invalid-date.js");
  const undo=[], seen=new Set(), D=ctx.Date, ordinary=D.prototype;
  const patch=(o,k,hooks)=>hookNumberUnit(undo,o,k,hooks,path);
  const values=invalid?[NaN,Infinity,-Infinity]:[undefined,null,5,"5",false];
  const labels=invalid?["NaN","Infinity","-Infinity"]:["undefined","null","5","5","false","5"];
  const width=labels.length;
  let phase="load",i=0,custom,fresh,conversions=0;
  const label=()=>"Date.prototype."+dateMethods[Math.floor(i/width)];
  function advance() {
    i++;
    phase=i===3*width?"done":invalid?"new":i%width===5?"convert":"assert";
  }
  try {
    const finish=observeDateTable(undo,ctx,path,()=>{
      assert.equal(phase,"load",path);
      const xs=ctx.invalidValues;
      assert.equal(Object.getPrototypeOf(xs),ctx.Array.prototype,path);
      assert.equal(xs.length,width,path);
      assert.deepEqual(Array.from(xs).slice(0,values.length),values,path);
      phase=invalid?"new":"assert";
      if(!invalid) {
        custom=xs[5];
        assert.equal(Object.getPrototypeOf(custom),ctx.Object.prototype,path);
        assert.deepEqual(Reflect.ownKeys(custom),["valueOf"],path);
        patch(custom,"valueOf",{
          apply(fn,self,args) {
            assert.equal(phase,"convert",path);
            assert.equal(self,custom,path);
            assert.equal(args.length,0,path);
            const n=Reflect.apply(fn,self,args);
            assert.equal(n,5,path);
            conversions++;
            phase="assert";
            return n;
          }
        });
      }
    });
    if(invalid) patch(ctx,"Date",{
      construct(fn,args,target) {
        assert.equal(phase,"new",path);
        assert.equal(target,ctx.Date,path);
        assert.deepEqual(Array.from(args),[values[i%width]],path);
        fresh=Reflect.construct(fn,args,target);
        assert.ok(!seen.has(fresh),path);
        seen.add(fresh);
        assert.equal(Object.getPrototypeOf(fresh),ordinary,path);
        assert.ok(Number.isNaN(Reflect.apply(ordinary.getTime,fresh,[])),path);
        phase="call";
        return fresh;
      }
    });
    for(const name of dateMethods)
      patch(ordinary,name,{
        apply(fn,self,args) {
          assert.equal(phase,"call",path);
          assert.equal(name,dateMethods[Math.floor(i/width)],path);
          assert.equal(args.length,0,path);
          assert.equal(self,invalid?fresh:ctx.invalidValues[i%width],path);
          if(invalid) {
            const out=Reflect.apply(fn,self,args);
            assert.equal(out,"Invalid Date",path);
            phase="assert";
            return out;
          }
          phase="brand";
          try { Reflect.apply(fn,self,args); } catch(error) {
            assert.equal(Object.getPrototypeOf(error),ctx.TypeError.prototype,path);
            assert.equal(error.constructor,ctx.TypeError,path);
            assert.ok(!seen.has(error),path);
            seen.add(error);
            phase="caught";
            throw error;
          }
          assert.fail("Expected a non-Date TypeError in "+path);
        }
      });
    patch(ctx.assert,invalid?"sameValue":"throws",{
      apply(fn,self,args) {
        assert.equal(phase,"assert",path);
        assert.equal(args.length,3,path);
        if(invalid) {
          assert.deepEqual(Array.from(args),["Invalid Date","Invalid Date",
            label()+' did not return "Invalid Date" for '+labels[i%width]],path);
        } else {
          assert.equal(args[0],ctx.TypeError,path);
          assert.equal(typeof args[1],"function",path);
          assert.equal(args[2],label()+" did not reject this = "+labels[i%width]+".",path);
          phase="call";
        }
        const out=Reflect.apply(fn,self,args);
        if(!invalid) assert.equal(phase,"caught",path);
        advance();
        return out;
      }
    });
    assert.equal(script.runInContext(ctx,{timeout:2300}),undefined,path);
    finish();
    assert.equal(phase,"done",path);
    assert.equal(i,invalid?9:18,path);
    assert.equal(seen.size,i,path);
    assert.equal(conversions,invalid?0:3,path);
    return i;
  } finally {
    for(const restore of undo) restore();
  }
}
