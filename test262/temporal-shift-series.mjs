import assert from "node:assert/strict";
import { Script } from "node:vm";

const shape=/^test\/built-ins\/Temporal\/(\w+)\/prototype\/(add|subtract)\/([\w-]+)\.js$/;
const cases={
  Duration:{"balance-negative-result":1,"balance-negative-time-units":6,basic:[8,18]},
  PlainDate:{"argument-string":[3,2],"balance-smaller-units-basic":14,"balance-smaller-units":4},
  PlainDateTime:{"argument-duration":1,"argument-string":1,"balance-negative-time-units":6,
    "hour-overflow":[2,3],"negative-duration":2},
  PlainTime:{"argument-duration":1,"argument-object":13,"argument-string":1,"balance-negative-time-units":6},
  PlainYearMonth:{"argument-duration-object":1,"argument-string":1,"subtract-from-last-representable-month":2},
};
const time=["hour","minute","second","millisecond","microsecond","nanosecond"];
const date=["year","month","monthCode","day"];
const fields={
  Duration:["years","months","weeks","days","hours","minutes","seconds","milliseconds","microseconds","nanoseconds"],
  PlainDate:date, PlainTime:time, PlainDateTime:[...date,...time], PlainYearMonth:date.slice(0,3),
};
const keys=[...fields.Duration].sort();
const snapshot=(x,f)=>fields[f].map(k=>x[k]);

export function shiftSeriesSite(path) {
  const m=shape.exec(path);
  if (!m) return;
  const [,family,op,file]=m;
  if (!Object.hasOwn(cases,family) || !Object.hasOwn(cases[family],file)) return;
  const size=cases[family][file];
  const count=Array.isArray(size)?size[Number(op==="subtract")]:size;
  const mixed=family==="PlainDateTime" && op==="subtract" && file==="hour-overflow";
  return {profile:"temporalShiftSeries",features:["Temporal"],family,count,op,mixed};
}

export function observeShiftSeries({path},script,ctx) {
  const {family,op,count,mixed}=shiftSeriesSite(path);
  const {Temporal:T,TemporalHelpers:H,Object:O}=
    new Script("({Temporal,TemporalHelpers,Object})").runInContext(ctx,{timeout:1000});
  const proto=T[family].prototype, outputs=new Set(), inputs=new Map();
  const remember=(x,f)=>{
    const values=snapshot(x,f);
    if (inputs.has(x)) assert.deepEqual(inputs.get(x).values,values,path);
    else inputs.set(x,{f,values});
  };
  let checked=0, pending;
  for (const method of ["add","subtract"]) {
    proto[method]=new Proxy(proto[method],{
      apply(fn,self,args) {
        assert.equal(pending,undefined,path);
        assert.equal(Object.getPrototypeOf(self),proto,path);
        assert.equal(method,mixed && checked===1?"add":op,path);
        assert.equal(args.length,1,path);
        remember(self,family);
        const [arg]=args, reads=[];
        let value=arg;
        if (typeof arg==="object") {
          if (Object.getPrototypeOf(arg)===T.Duration.prototype) remember(arg,"Duration");
          else {
            assert.equal(Object.getPrototypeOf(arg),O.prototype,path);
            value=new Proxy(arg,{
              get(target,key,receiver) { reads.push(key); return Reflect.get(target,key,receiver); },
            });
          }
        } else assert.equal(typeof arg,"string",path);
        const result=Reflect.apply(fn,self,[value]);
        if (value!==arg) assert.deepEqual(reads,keys,path);
        assert.equal(Object.getPrototypeOf(result),proto,path);
        assert.ok(!inputs.has(result) && !outputs.has(result),path);
        outputs.add(result);
        pending=result;
        return result;
      },
    });
  }
  const name="assert"+family;
  H[name]=new Proxy(H[name],{
    apply(fn,self,args) {
      const width=fields[family].length;
      assert.equal(self,H,path);
      assert.ok(pending!==undefined && args[0]===pending,path);
      assert.ok(args.length===width+1 || args.length===width+2,path);
      if (args.length===width+2) assert.equal(typeof args.at(-1),"string",path);
      assert.deepEqual(snapshot(pending,family),[...args].slice(1,width+1),path);
      pending=undefined;
      ++checked;
      return Reflect.apply(fn,self,args);
    },
  });
  assert.equal(script.runInContext(ctx,{timeout:1800}),undefined,path);
  assert.equal(pending,undefined,path);
  assert.deepEqual([outputs.size,checked],[count,count],path);
  for (const [x,{f,values}] of inputs) assert.deepEqual(snapshot(x,f),values,path);
}
