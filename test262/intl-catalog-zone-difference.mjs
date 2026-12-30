import assert from "node:assert/strict";
import { Script } from "node:vm";
import { sha256 } from "./inventory.mjs";
import { scriptContext } from "./realm.mjs";
import { catalogDisplayMetadata, inventory } from "./intl-catalog-display.mjs";

const target="test/intl402/Intl/supportedValuesOf/timeZones-include-non-continental.js";
const missing=[...Array.from({length:12},(_,i)=>"Etc/GMT+"+(i+1)),
  ...Array.from({length:14},(_,i)=>"Etc/GMT-"+(i+1)), "UTC"];
const first="non-continental timezone Etc/GMT+1 is not supported";

export function catalogZoneMessage(path) {
  assert.equal(path,target);
  return first;
}

export function observeIntlCatalogZoneDifference(row,source,harness,mode) {
  const {path}=row;
  assert.equal(path,target);
  catalogDisplayMetadata(row,"intlCatalogDisplayZone");
  assert.equal(row.sha256,sha256(source),path);
  assert.ok(row.modes.includes(mode),path);
  const directive=mode==="strict"?'"use strict";\n':"";
  const script=new Script(directive+source,{filename:path});
  function fresh() {
    const ctx=scriptContext({codeGeneration:{strings:false,wasm:false}});
    for (const name of row.harness)
      new Script(harness.get(name),{filename:"harness/"+name}).runInContext(ctx,{timeout:1000});
    return ctx;
  }
  function fails(ctx) {
    const proto=ctx.Test262Error.prototype;
    assert.throws(()=>script.runInContext(ctx,{timeout:1800}),
      e=>Object.getPrototypeOf(e)===proto && e.message===first,path);
  }
  function values(ctx,actual) {
    const x=inventory(ctx,path,actual);
    assert.equal(x.length,418,path);
    assert.deepEqual(missing.filter(t=>x.includes(t)),[],path);
    return x;
  }
  fails(fresh());
  const ctx=fresh();
  const receiver=ctx.Intl;
  const d=Object.getOwnPropertyDescriptor(receiver,"supportedValuesOf");
  const proto=ctx.Array.prototype;
  const e=Object.getOwnPropertyDescriptor(proto,"includes");
  let list;
  const visits=[];
  try {
    Object.defineProperty(receiver,"supportedValuesOf",{...d,value:new Proxy(d.value,{
      apply(fn,self,args) {
        assert.ok(!list && self===receiver,path);
        assert.deepEqual(Array.from(args),["timeZone"],path);
        list=Reflect.apply(fn,self,args);
        return list;
      }
    })});
    Object.defineProperty(proto,"includes",{...e,value:new Proxy(e.value,{
      apply(fn,self,args) {
        const out=Reflect.apply(fn,self,args);
        if (list && self===list) visits.push([Array.from(args),out]);
        return out;
      }
    })});
    fails(ctx);
    assert.deepEqual(visits,[[[missing[0]],false]],path);
  } finally {
    Object.defineProperty(proto,"includes",e);
    Object.defineProperty(receiver,"supportedValuesOf",d);
  }
  const independent=fresh();
  const checked=new Script(directive+'Intl.supportedValuesOf("timeZone")')
    .runInContext(independent,{timeout:1200});
  assert.deepEqual(values(ctx,list),values(independent,checked),path);
  return visits.length;
}
