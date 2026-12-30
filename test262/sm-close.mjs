import assert from "node:assert/strict";
import { Script } from "node:vm";
import { makeObserver, sameChecks } from "./try-flow.mjs";
export { requireSmThrows } from "./sm-poison.mjs";

const cases = new Map([
  ["test/staging/sm/generators/yield-star-iterator-close.js",{"sha256":"7f337d323183b2cc5c9c209091da8e1a57ca9a89884a98f1ab3c227590399654","kind":"close","probes":25,"profile":"smClose"}],
]);

export const smClose=makeObserver(cases,(ctx,{path},mode,{probes})=>{
  const proto=new Script("Object.getPrototypeOf(function*(){}).prototype").runInContext(ctx,{timeout:1000});
  const saved=new Map();
  const type=ctx.TypeError;
  const expected=[];
  const row=v=>expected.push([v,v]);
  for(const v of [1,1,1,true,"iter.return",2,2,2,false,"iter.return",3,3,4]) row(v);
  expected.push(["in iter.return","in iter.return",undefined]);
  for(const v of [4,5,6,"in test",7]) row(v);
  expected.push(["foo","foo",undefined]);
  row(1);row(7);
  assert.equal(expected.length+3,probes,path);
  const same=sameChecks(ctx,path,expected);
  const next=["next",[],false],end=["next",[],true,undefined];
  const series=[
    [next,["throw",["foo"],"type"],end],
    [next,["return",["test return"],true,"iter.return"],end],
    [next,["return",["test return"],false,"iter.return"],next],
    [next,["return",["in test"],"thrown","in iter.return"]],
    [next,["return",["foo"],"type"]],
    [next,["throw",["foo"],"type"]],
    [next,["return",["in test"],true,undefined]],
    [next,["throw",["foo"],"thrown","foo"]]
  ];
  let trial=0, index=0, failures=0;
  const gens=new Set();
  let active;
  for (const key of ["next","return","throw"]) {
    const desc=Object.getOwnPropertyDescriptor(proto,key);
    saved.set(key,desc);
    const value=new Proxy(desc.value,{
      apply(fn,receiver,args) {
        assert.ok(trial<series.length,path);
        const cases=series[trial];
        const [op,params,done,v]=cases[index];
        if(index===0) {
          assert.ok(!gens.has(receiver),path);
          gens.add(receiver);
          active=receiver;
        }
        assert.equal(receiver,active,path);
        assert.equal(key,op,path);
        assert.deepEqual([...args],params,path);
        if(++index===cases.length) {
          trial++;index=0;
        }
        let out;
        try {
          out=Reflect.apply(fn,receiver,args);
        } catch(e) {
          if(done==="type") assert.equal(Object.getPrototypeOf(e),type.prototype,path);
          else {
            assert.equal(done,"thrown",path);
            assert.equal(e,v,path);
          }
          throw e;
        }
        assert.equal(typeof done,"boolean",path);
        assert.equal(out.done,done,path);
        assert.equal(out.value,v,path);
        assert.equal(Object.hasOwn(out,"value"),op!=="next"||done,path);
        return out;
      }
    });
    Object.defineProperty(proto,key,{...desc,value});
  }
  ctx.assert.throws=new Proxy(ctx.assert.throws,{
    apply(fn,self,args) {
      assert.equal(args[0],type,path);
      assert.equal(args.length,failures===2?3:2,path);
      if(failures===2) assert.equal(args[2],"non-object",path);
      failures++;
      return Reflect.apply(fn,self,args);
    }
  });
  return result=>{
    try {
      same();
      assert.equal(result,undefined,path);
      assert.equal(failures,3,path);
      assert.equal(trial,series.length,path);
      assert.equal(gens.size,8,path);
      assert.equal(index,0,path);
    } finally {
      for(const [key,descriptor] of saved) Object.defineProperty(proto,key,descriptor);
    }
  };
});
